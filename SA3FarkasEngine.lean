module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

@[expose] public section

/-!
# Level-3 Sherali–Adams (`SA3`) Exact Integer Farkas Positivstellensatz Proof Engine

This standalone pure-Mathlib Lean 4.36.0 module provides a **kernel-verified** (`decide +kernel`)
exact-integer **Level-3 Sherali–Adams (`SA3`) Farkas certificate checker** for off-diagonal
van der Waerden upper bounds `W(3, k) ≤ N` (both in the Goldbach platform `good k N` predicate
and in the `FormalConjectures` / Palomar `Green14.W 3 k ≤ N` and `Green14.W 3 k = N` predicates).

## Mathematical Principle (Zero-Branching & Tiny-Tree Algebraic Positivstellensatz Proofs)

Given any 2-coloring `f : ℕ → Fin 2` of `{1, ..., N}` avoiding Red (`0`) 3-APs and Blue (`1`)
`k`-APs, define the 0-indexed binary Red indicator `x i : ℤ := if f (i + 1) = 0 then 1 else 0`.
Under any node-local bitmasks `(f1Mask, f0Mask)` (recording `x_i = 1` for `i ∈ F₁` and `x_i = 0`
for `i ∈ F₀`, both `0` in zero-branching proofs):
- Every 3-AP triple satisfies `x a * x b * x c = 0`;
- Every `zero_pair` `(a < b)` completing a 3-AP with some `w ∈ F₁` satisfies `x a * x b = 0`
  and `x a + x b - 1 ≤ 0`;
- Every lifted `SA3` inequality `g_m(x) ≤ 0` of degree `≤ 3` holds:
  - Triple orthants: `-(L(a, s₁) * L(b, s₂) * L(c, s₃)) ≤ 0`
  - Lifted `k`-AP hitting cuts: `M(x) * (1 - ∑_{j=0}^{k-1} x_{a + j*d}) ≤ 0`
  - Lifted 3-AP exclusion cuts: `M(x) * (x_a + x_{a+d} + x_{a+2*d} - 2) ≤ 0`
  - Lifted node-local zero-pair cuts: `M(x) * (x_a + x_b - 1) ≤ 0`
  - Optional fixed-bit cuts: `1 - x_i ≤ 0` (`i ∈ F₁`) or `x_i ≤ 0` (`i ∈ F₀`)

Multiplying each valid cut `g_m(x) ≤ 0` by a nonnegative integer dual weight `w_m : ℕ` and
expanding into canonical reduced multilinear monomials in an LSB-indexed `SparseTree`
(`O(log M)` updates, zero array copying) yields `C₀ + ∑_S C_S m_S(x) ≤ 0`.
Since `0 ≤ m_S(x) ≤ 1` for every monomial, `C₀ + ∑_S min(0, C_S) ≤ 0`.
Verifying `0 < C₀ + ∑_S min(0, C_S)` inside the Lean 4 kernel (`decide +kernel`) unconditionally
proves `False`. For larger `k`, `SA3ProofTree` additionally supports sound elementary unit
propagation (`UCPStep`) and palindromic mirror-pair symmetry (`mirrorPair`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ### Part 1: Exact `FormalConjectures` / Palomar & Goldbach Predicates -/

section Definitions

variable {α : Type*} [AddCommMonoid α]

/-- `s` is the arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end Definitions

namespace Green14

open Set

/-- `N` is in this set if every 2-colouring of `{1, ..., N}` has a colour-`0` AP of length `k` or a
colour-`1` AP of length `r`. Matches `FormalConjectures/GreensOpenProblems/14.lean`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The least `N` in `mixedMonoAPGuaranteeSet k r`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

end Green14

namespace SA3Farkas

open Set

/-- Exact Goldbach platform predicate (`L-ben-green-mixed-three-*`): every 2-coloring of `{1, ..., N}`
contains either a color-`0` (Red) 3-AP or a color-`1` (Blue) `k`-AP. -/
def good (k N : ℕ) : Prop :=
  ∀ f : ℕ → Fin 2, ∃ b : Fin 2, ∃ x d : ℕ, 1 ≤ x ∧ 0 < d ∧
    ∀ i : ℕ, i < (if b = 0 then 3 else k) → x + i * d ≤ N ∧ f (x + i * d) = b

/-! ### Part 2: Kernel-Fast Sparse Binary Tree Accumulator (`O(log M)` updates, zero array copying) -/

/-- Sparse binary tree mapping `Nat` keys `< 2^d` (indexed LSB-first) to `Int` coefficients. -/
inductive SparseTree where
  | empty : SparseTree
  | leaf : Int → SparseTree
  | node : SparseTree → SparseTree → SparseTree
  deriving Repr, DecidableEq

/-- Uniform depth invariant ensuring all leaves sit at depth `d`. -/
def HasDepth : Nat → SparseTree → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node l r => HasDepth d l ∧ HasDepth d r

/-- Add `v` to the coefficient stored at key `k` in a depth-`d` `SparseTree`. -/
def addAt : Nat → Nat → Int → SparseTree → SparseTree
  | 0, _, v, .empty => .leaf v
  | 0, _, v, .leaf c => .leaf (c + v)
  | 0, _, _, t => t
  | d + 1, k, v, .empty =>
    if k % 2 == 0 then .node (addAt d (k / 2) v .empty) .empty
    else .node .empty (addAt d (k / 2) v .empty)
  | d + 1, k, v, .node l r =>
    if k % 2 == 0 then .node (addAt d (k / 2) v l) r
    else .node l (addAt d (k / 2) v r)
  | _ + 1, _, _, t => t

/-- Evaluate a `SparseTree` against an arbitrary monomial valuation `m : Nat → Int`. -/
def evalTree (m : Nat → Int) : SparseTree → Int
  | .empty => 0
  | .leaf c => c * m 0
  | .node l r => evalTree (fun k => m (2 * k)) l + evalTree (fun k => m (2 * k + 1)) r

/-- Sum of `min(0, c)` over all leaves of a `SparseTree`. -/
def negSumTree : SparseTree → Int
  | .empty => 0
  | .leaf c => if c < 0 then c else 0
  | .node l r => negSumTree l + negSumTree r

lemma hasDepth_empty (d : Nat) : HasDepth d .empty := by
  cases d <;> trivial

lemma hasDepth_addAt (d k : Nat) (v : Int) (t : SparseTree) (ht : HasDepth d t) :
    HasDepth d (addAt d k v t) := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty => trivial
    | leaf c => trivial
    | node l r => exact False.elim ht
  | succ d ih =>
    cases t with
    | empty =>
      simp only [addAt]
      split
      · exact ⟨ih (k / 2) .empty (hasDepth_empty d), hasDepth_empty d⟩
      · exact ⟨hasDepth_empty d, ih (k / 2) .empty (hasDepth_empty d)⟩
    | leaf c => exact False.elim ht
    | node l r =>
      simp only [addAt]
      split
      · exact ⟨ih (k / 2) l ht.1, ht.2⟩
      · exact ⟨ht.1, ih (k / 2) r ht.2⟩

lemma evalTree_addAt (m : Nat → Int) (d k : Nat) (v : Int) (t : SparseTree)
    (ht : HasDepth d t) (hk : k < 2 ^ d) :
    evalTree m (addAt d k v t) = evalTree m t + v * m k := by
  induction d generalizing m k t with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    cases t with
    | empty => simp [addAt, evalTree]
    | leaf c => simp [addAt, evalTree, add_mul]
    | node l r => exact False.elim ht
  | succ d ih =>
    have hkd : k / 2 < 2 ^ d := by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    cases t with
    | empty =>
      simp only [addAt]
      split
      · rename_i hev
        have hmod : k % 2 = 0 := by simpa using hev
        have hk_eq : 2 * (k / 2) = k := by omega
        simp only [evalTree]
        rw [ih (fun j => m (2 * j)) (k / 2) .empty (hasDepth_empty d) hkd, hk_eq]
        simp [evalTree]
      · rename_i hodd
        have hmod : k % 2 = 1 := by
          have : ¬ (k % 2 = 0) := by simpa using hodd
          omega
        have hk_eq : 2 * (k / 2) + 1 = k := by omega
        simp only [evalTree]
        rw [ih (fun j => m (2 * j + 1)) (k / 2) .empty (hasDepth_empty d) hkd, hk_eq]
        simp [evalTree]
    | leaf c => exact False.elim ht
    | node l r =>
      simp only [addAt]
      split
      · rename_i hev
        have hmod : k % 2 = 0 := by simpa using hev
        have hk_eq : 2 * (k / 2) = k := by omega
        simp only [evalTree]
        rw [ih (fun j => m (2 * j)) (k / 2) l ht.1 hkd, hk_eq]
        ring
      · rename_i hodd
        have hmod : k % 2 = 1 := by
          have : ¬ (k % 2 = 0) := by simpa using hodd
          omega
        have hk_eq : 2 * (k / 2) + 1 = k := by omega
        simp only [evalTree]
        rw [ih (fun j => m (2 * j + 1)) (k / 2) r ht.2 hkd, hk_eq]
        ring

lemma negSumTree_le_evalTree (m : Nat → Int) (hm : ∀ k, 0 ≤ m k ∧ m k ≤ 1) (t : SparseTree) :
    negSumTree t ≤ evalTree m t := by
  induction t generalizing m with
  | empty => simp [negSumTree, evalTree]
  | leaf c =>
    simp only [negSumTree, evalTree]
    have h0 := hm 0
    split
    · rename_i hneg
      nlinarith
    · rename_i hnn
      nlinarith
  | node l r ihl ihr =>
    simp only [negSumTree, evalTree]
    exact add_le_add
      (ihl (fun k => m (2 * k)) (fun k => hm (2 * k)))
      (ihr (fun k => m (2 * k + 1)) (fun k => hm (2 * k + 1)))

/-! ### Part 3: Canonical Degree-≤3 Multilinear Monomials & Reduced Polynomial Accumulator -/

/-- Sort three natural numbers into nondecreasing order `(a, b, c)`. -/
def sort3 (i j k : Nat) : Nat × Nat × Nat :=
  let (a, b) := if i ≤ j then (i, j) else (j, i)
  if k < a then (k, a, b)
  else if k < b then (a, k, b)
  else (a, b, k)

/-- Canonical triple representation of a nonempty subset of `{i, j, k}` (using `x_t^2 = x_t`):
- Singleton `{a}` ↦ `(a, a, a)`
- Pair `{a < b}` ↦ `(a, a, b)`
- Triple `{a < b < c}` ↦ `(a, b, c)` -/
def canon3 (i j k : Nat) : Nat × Nat × Nat :=
  let (a, b, c) := sort3 i j k
  if b == c then (a, a, b) else (a, b, c)

/-- Test whether a canonical triple `(a, b, c)` forms a strictly increasing 3-AP. -/
def is3APTriple (a b c : Nat) : Bool :=
  decide (a < b ∧ b < c ∧ a + c = 2 * b)

/-- Test whether pair `(a, b)` with `a < b` completes a 3-AP with some index `w ∈ f1Mask`.
When `true`, `x_a * x_b = 0` and `x_a + x_b ≤ 1` hold on every valid coloring extending `f1Mask`. -/
def isZeroPair (N f1Mask a b : Nat) : Bool :=
  decide (a < b) &&
    ((decide (b ≤ 2 * a) && f1Mask.testBit (2 * a - b)) ||
     (decide ((a + b) % 2 = 0) && f1Mask.testBit ((a + b) / 2)) ||
     (decide (2 * b - a < N) && f1Mask.testBit (2 * b - a)))

/-- Decode a packed base-`B` key `a + B * (b + B * c)` into `x a * x b * x c`. -/
def monVal (B : Nat) (x : Nat → Int) (k : Nat) : Int :=
  let a := k % B
  let b := (k / B) % B
  let c := k / (B * B)
  x a * x b * x c

/-- Accumulator holding the constant term and the sparse tree of non-zero reduced monomials. -/
structure PolyAcc where
  const : Int
  monos : SparseTree
  deriving Repr, DecidableEq

def PolyAcc.zero : PolyAcc := ⟨0, .empty⟩

def evalPolyAcc (B : Nat) (x : Nat → Int) (acc : PolyAcc) : Int :=
  acc.const + evalTree (monVal B x) acc.monos

/-- Insert `v` directly at packed key `(a, b, c)` in `acc.monos`. -/
def addMonoRaw (shift : Nat) (acc : PolyAcc) (a b c : Nat) (v : Int) : PolyAcc :=
  let B := 2 ^ shift
  let key := a + B * (b + B * c)
  { acc with monos := addAt (3 * shift) key v acc.monos }

/-- Insert reduced pair `v * (x p * x q)`, dropping `zero_pair`s (`x a * x b = 0`). -/
def addPairRaw (N shift f1Mask : Nat) (acc : PolyAcc) (p q : Nat) (v : Int) : PolyAcc :=
  let (a, b) := if p ≤ q then (p, q) else (q, p)
  if isZeroPair N f1Mask a b then acc
  else addMonoRaw shift acc a a b v

/-- Insert reduced triple `v * (x i * x j * x k)`, dropping 3-APs and `zero_pair` supersets. -/
def addTripleRaw (N shift f1Mask : Nat) (acc : PolyAcc) (i j k : Nat) (v : Int) : PolyAcc :=
  let (a, b, c) := canon3 i j k
  if is3APTriple a b c || isZeroPair N f1Mask a b ||
      isZeroPair N f1Mask a c || isZeroPair N f1Mask b c then acc
  else addMonoRaw shift acc a b c v

/-- Add `v * (x i * x j * x k)` into `acc`, substituting `x_t = 0` (`t ∈ f0Mask`),
`x_t = 1` (`t ∈ f1Mask`), `x_a * x_b = 0` (`zero_pair`), and `x_a * x_b * x_c = 0` (`3-AP`). -/
def addMonoReduced (N shift f1Mask f0Mask : Nat) (acc : PolyAcc) (i j k : Nat) (v : Int) : PolyAcc :=
  if v == 0 then acc
  else if f0Mask.testBit i || f0Mask.testBit j || f0Mask.testBit k then acc
  else
    match f1Mask.testBit i, f1Mask.testBit j, f1Mask.testBit k with
    | true,  true,  true  => { acc with const := acc.const + v }
    | true,  true,  false => addMonoRaw shift acc k k k v
    | true,  false, true  => addMonoRaw shift acc j j j v
    | false, true,  true  => addMonoRaw shift acc i i i v
    | true,  false, false => addPairRaw N shift f1Mask acc j k v
    | false, true,  false => addPairRaw N shift f1Mask acc i k v
    | false, false, true  => addPairRaw N shift f1Mask acc i j v
    | false, false, false => addTripleRaw N shift f1Mask acc i j k v

lemma bin_sq (x : Nat → Int) (hbin : ∀ t, x t = 0 ∨ x t = 1) (t : Nat) :
    x t * x t = x t := by
  rcases hbin t with h | h <;> simp [h]

lemma addConst_eval (B : Nat) (x : Nat → Int) (acc : PolyAcc) (v : Int) :
    evalPolyAcc B x { acc with const := acc.const + v } = evalPolyAcc B x acc + v := by
  simp only [evalPolyAcc]
  ring

lemma monVal_key (B : Nat) (x : Nat → Int) {a b c : Nat} (ha : a < B) (hb : b < B) :
    monVal B x (a + B * (b + B * c)) = x a * x b * x c := by
  have hBpos : 0 < B := by omega
  have h1 : (a + B * (b + B * c)) % B = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a + B * (b + B * c)) / B = b + B * c := by
    rw [Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h3 : (b + B * c) % B = b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have h4 : (a + B * (b + B * c)) / (B * B) = c := by
    rw [← Nat.div_div_eq_div_mul, h2, Nat.add_mul_div_left _ _ hBpos,
      Nat.div_eq_of_lt hb, Nat.zero_add]
  simp only [monVal, h1, h2, h3, h4]

lemma key_lt_pow (shift a b c : Nat) (ha : a < 2 ^ shift) (hb : b < 2 ^ shift)
    (hc : c < 2 ^ shift) :
    a + 2 ^ shift * (b + 2 ^ shift * c) < 2 ^ (3 * shift) := by
  set B := 2 ^ shift
  have hB3 : 2 ^ (3 * shift) = B * (B * B) := by
    dsimp [B]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hB3]
  have h1 : b + B * c + 1 ≤ B * B := by
    have : c + 1 ≤ B := hc
    nlinarith
  nlinarith

lemma sort3_prod (x : Nat → Int) (i j k : Nat) :
    let t := sort3 i j k
    x t.1 * x t.2.1 * x t.2.2 = x i * x j * x k := by
  unfold sort3
  by_cases h1 : i ≤ j <;> simp only [h1, ↓reduceIte] <;> split_ifs <;> ring

lemma sort3_bounds {N i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    let t := sort3 i j k
    t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N := by
  unfold sort3
  by_cases h1 : i ≤ j <;> simp only [h1, ↓reduceIte] <;> split_ifs <;>
    exact ⟨by assumption, by assumption, by assumption⟩

lemma canon3_prod (x : Nat → Int) (hbin : ∀ t, x t = 0 ∨ x t = 1) (i j k : Nat) :
    let t := canon3 i j k
    x t.1 * x t.2.1 * x t.2.2 = x i * x j * x k := by
  unfold canon3
  have hsp := sort3_prod x i j k
  rcases hsort : sort3 i j k with ⟨a, b, c⟩
  rw [hsort] at hsp
  dsimp only
  split
  · rename_i hbc
    have hEq : b = c := by simpa using hbc
    subst hEq
    have hidA := bin_sq x hbin a
    have hidB := bin_sq x hbin b
    calc x a * x a * x b = x a * x b := by rw [hidA]
      _ = x a * (x b * x b) := by rw [hidB]
      _ = x a * x b * x b := by ring
      _ = x i * x j * x k := hsp
  · exact hsp

lemma canon3_bounds {N i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    let t := canon3 i j k
    t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N := by
  unfold canon3
  have hsb := sort3_bounds hi hj hk
  rcases hsort : sort3 i j k with ⟨a, b, c⟩
  rw [hsort] at hsb
  dsimp only
  split
  · exact ⟨hsb.1, hsb.1, hsb.2.1⟩
  · exact hsb

lemma zeroPair_prod_zero {N f1Mask a b : Nat} (x : Nat → Int)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hno3 : ∀ p d : Nat, 0 < d → p + 2 * d < N → x p * x (p + d) * x (p + 2 * d) = 0)
    (ha : a < N) (hb : b < N) (hzp : isZeroPair N f1Mask a b = true) :
    x a * x b = 0 := by
  simp only [isZeroPair, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hzp
  rcases hzp with ⟨hab, (⟨h1, hbit⟩ | ⟨h2, hbit⟩) | ⟨h3, hbit⟩⟩
  · have hw : x (2 * a - b) = 1 := hf1 (2 * a - b) (by omega) hbit
    have h0 := hno3 (2 * a - b) (b - a) (by omega) (by omega)
    have e1 : 2 * a - b + (b - a) = a := by omega
    have e2 : 2 * a - b + 2 * (b - a) = b := by omega
    rw [e1, e2, hw, one_mul] at h0
    exact h0
  · have hw : x ((a + b) / 2) = 1 := hf1 ((a + b) / 2) (by omega) hbit
    have h0 := hno3 a ((a + b) / 2 - a) (by omega) (by omega)
    have e1 : a + ((a + b) / 2 - a) = (a + b) / 2 := by omega
    have e2 : a + 2 * ((a + b) / 2 - a) = b := by omega
    rw [e1, e2, hw, mul_one] at h0
    exact h0
  · have hw : x (2 * b - a) = 1 := hf1 (2 * b - a) h3 hbit
    have h0 := hno3 a (b - a) (by omega) (by omega)
    have e1 : a + (b - a) = b := by omega
    have e2 : a + 2 * (b - a) = 2 * b - a := by omega
    rw [e1, e2, hw, mul_one] at h0
    exact h0

lemma hasDepth_addMonoRaw (shift : Nat) (acc : PolyAcc) (a b c : Nat) (v : Int)
    (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addMonoRaw shift acc a b c v).monos :=
  hasDepth_addAt (3 * shift) _ v acc.monos hacc

lemma evalPolyAcc_addMonoRaw {N shift : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos)
    {a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N) (v : Int) :
    evalPolyAcc (2 ^ shift) x (addMonoRaw shift acc a b c v) =
      evalPolyAcc (2 ^ shift) x acc + v * (x a * x b * x c) := by
  have haB : a < 2 ^ shift := lt_of_lt_of_le ha hN
  have hbB : b < 2 ^ shift := lt_of_lt_of_le hb hN
  have hcB : c < 2 ^ shift := lt_of_lt_of_le hc hN
  have hkey := key_lt_pow shift a b c haB hbB hcB
  simp only [addMonoRaw, evalPolyAcc]
  rw [evalTree_addAt (monVal (2 ^ shift) x) (3 * shift) _ v acc.monos hacc hkey]
  rw [monVal_key (2 ^ shift) x haB hbB]
  ring

lemma hasDepth_addPairRaw (N shift f1Mask : Nat) (acc : PolyAcc) (p q : Nat) (v : Int)
    (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addPairRaw N shift f1Mask acc p q v).monos := by
  unfold addPairRaw
  by_cases hpq : p ≤ q <;> simp only [hpq, ↓reduceIte] <;> split
  · exact hacc
  · exact hasDepth_addMonoRaw shift acc _ _ _ v hacc
  · exact hacc
  · exact hasDepth_addMonoRaw shift acc _ _ _ v hacc

lemma evalPolyAcc_addPairRaw {N shift f1Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hno3 : ∀ p d : Nat, 0 < d → p + 2 * d < N → x p * x (p + d) * x (p + 2 * d) = 0)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos)
    {p q : Nat} (hp : p < N) (hq : q < N) (v : Int) :
    evalPolyAcc (2 ^ shift) x (addPairRaw N shift f1Mask acc p q v) =
      evalPolyAcc (2 ^ shift) x acc + v * (x p * x q) := by
  unfold addPairRaw
  by_cases hpq : p ≤ q
  · simp only [hpq, ↓reduceIte]
    by_cases hzp : isZeroPair N f1Mask p q = true
    · simp only [hzp, ↓reduceIte]
      have h0 := zeroPair_prod_zero x hf1 hno3 hp hq hzp
      rw [h0]; ring
    · have hzpf : isZeroPair N f1Mask p q = false := Bool.eq_false_iff.mpr hzp
      simp only [hzpf, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyAcc_addMonoRaw x hN acc hacc hp hp hq v, bin_sq x hbin p]
  · simp only [hpq, ↓reduceIte]
    by_cases hzp : isZeroPair N f1Mask q p = true
    · simp only [hzp, ↓reduceIte]
      have h0 := zeroPair_prod_zero x hf1 hno3 hq hp hzp
      have h0' : x p * x q = 0 := by linarith
      rw [h0']; ring
    · have hzpf : isZeroPair N f1Mask q p = false := Bool.eq_false_iff.mpr hzp
      simp only [hzpf, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyAcc_addMonoRaw x hN acc hacc hq hq hp v, bin_sq x hbin q]
      ring

lemma hasDepth_addTripleRaw (N shift f1Mask : Nat) (acc : PolyAcc) (i j k : Nat) (v : Int)
    (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addTripleRaw N shift f1Mask acc i j k v).monos := by
  unfold addTripleRaw
  dsimp only
  split
  · exact hacc
  · exact hasDepth_addMonoRaw shift acc _ _ _ v hacc

lemma evalPolyAcc_addTripleRaw {N shift f1Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hno3 : ∀ p d : Nat, 0 < d → p + 2 * d < N → x p * x (p + d) * x (p + 2 * d) = 0)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos)
    {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) (v : Int) :
    evalPolyAcc (2 ^ shift) x (addTripleRaw N shift f1Mask acc i j k v) =
      evalPolyAcc (2 ^ shift) x acc + v * (x i * x j * x k) := by
  unfold addTripleRaw
  have hcb := canon3_bounds hi hj hk
  have hcp := canon3_prod x hbin i j k
  rcases hcan : canon3 i j k with ⟨a, b, c⟩
  rw [hcan] at hcb hcp
  dsimp only at hcb hcp ⊢
  by_cases hdrop : (is3APTriple a b c || isZeroPair N f1Mask a b ||
      isZeroPair N f1Mask a c || isZeroPair N f1Mask b c) = true
  · simp only [hdrop, ↓reduceIte]
    have hzero : x a * x b * x c = 0 := by
      simp only [Bool.or_eq_true] at hdrop
      rcases hdrop with ((h3 | hzp1) | hzp2) | hzp3
      · have h3' : a < b ∧ b < c ∧ a + c = 2 * b := by simpa [is3APTriple] using h3
        have h := hno3 a (b - a) (by omega) (by omega)
        have e1 : a + (b - a) = b := by omega
        have e2 : a + 2 * (b - a) = c := by omega
        rwa [e1, e2] at h
      · have h0 := zeroPair_prod_zero x hf1 hno3 hcb.1 hcb.2.1 hzp1
        rw [h0, zero_mul]
      · have h0 := zeroPair_prod_zero x hf1 hno3 hcb.1 hcb.2.2 hzp2
        calc x a * x b * x c = (x a * x c) * x b := by ring
          _ = 0 := by rw [h0, zero_mul]
      · have h0 := zeroPair_prod_zero x hf1 hno3 hcb.2.1 hcb.2.2 hzp3
        calc x a * x b * x c = x a * (x b * x c) := by ring
          _ = 0 := by rw [h0, mul_zero]
    rw [← hcp, hzero]
    ring
  · have hdropf : (is3APTriple a b c || isZeroPair N f1Mask a b ||
        isZeroPair N f1Mask a c || isZeroPair N f1Mask b c) = false :=
      Bool.eq_false_iff.mpr hdrop
    simp only [hdropf, Bool.false_eq_true, ↓reduceIte]
    rw [evalPolyAcc_addMonoRaw x hN acc hacc hcb.1 hcb.2.1 hcb.2.2 v, hcp]

lemma hasDepth_addMonoReduced (N shift f1Mask f0Mask : Nat) (acc : PolyAcc)
    (i j k : Nat) (v : Int) (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addMonoReduced N shift f1Mask f0Mask acc i j k v).monos := by
  unfold addMonoReduced
  split
  · exact hacc
  · split
    · exact hacc
    · cases f1Mask.testBit i <;> cases f1Mask.testBit j <;> cases f1Mask.testBit k
      · exact hasDepth_addTripleRaw N shift f1Mask acc i j k v hacc
      · exact hasDepth_addPairRaw N shift f1Mask acc i j v hacc
      · exact hasDepth_addPairRaw N shift f1Mask acc i k v hacc
      · exact hasDepth_addMonoRaw shift acc i i i v hacc
      · exact hasDepth_addPairRaw N shift f1Mask acc j k v hacc
      · exact hasDepth_addMonoRaw shift acc j j j v hacc
      · exact hasDepth_addMonoRaw shift acc k k k v hacc
      · exact hacc

lemma evalPolyAcc_addMonoReduced {N shift f1Mask f0Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hf0 : ∀ t < N, f0Mask.testBit t = true → x t = 0)
    (hno3 : ∀ p d : Nat, 0 < d → p + 2 * d < N → x p * x (p + d) * x (p + 2 * d) = 0)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos)
    {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) (v : Int) :
    evalPolyAcc (2 ^ shift) x (addMonoReduced N shift f1Mask f0Mask acc i j k v) =
      evalPolyAcc (2 ^ shift) x acc + v * (x i * x j * x k) := by
  unfold addMonoReduced
  by_cases hv : v == 0
  · have hv0 : v = 0 := by simpa using hv
    subst hv0
    simp
  · have hvf : (v == 0) = false := Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (f0Mask.testBit i || f0Mask.testBit j || f0Mask.testBit k) = true
    · simp only [hzero, ↓reduceIte]
      simp only [Bool.or_eq_true] at hzero
      rcases hzero with (h0 | h0) | h0
      · rw [hf0 i hi h0]; ring
      · rw [hf0 j hj h0]; ring
      · rw [hf0 k hk h0]; ring
    · have hzerof : (f0Mask.testBit i || f0Mask.testBit j || f0Mask.testBit k) = false :=
        Bool.eq_false_iff.mpr hzero
      simp only [hzerof, Bool.false_eq_true, ↓reduceIte]
      rcases h1 : f1Mask.testBit i <;> rcases h2 : f1Mask.testBit j <;> rcases h3 : f1Mask.testBit k
      · exact evalPolyAcc_addTripleRaw x hN hbin hf1 hno3 acc hacc hi hj hk v
      · rw [evalPolyAcc_addPairRaw x hN hbin hf1 hno3 acc hacc hi hj v, hf1 k hk h3]; ring
      · rw [evalPolyAcc_addPairRaw x hN hbin hf1 hno3 acc hacc hi hk v, hf1 j hj h2]; ring
      · rw [evalPolyAcc_addMonoRaw x hN acc hacc hi hi hi v,
          bin_sq x hbin i, bin_sq x hbin i, hf1 j hj h2, hf1 k hk h3]; ring
      · rw [evalPolyAcc_addPairRaw x hN hbin hf1 hno3 acc hacc hj hk v, hf1 i hi h1]; ring
      · rw [evalPolyAcc_addMonoRaw x hN acc hacc hj hj hj v,
          bin_sq x hbin j, bin_sq x hbin j, hf1 i hi h1, hf1 k hk h3]; ring
      · rw [evalPolyAcc_addMonoRaw x hN acc hacc hk hk hk v,
          bin_sq x hbin k, bin_sq x hbin k, hf1 i hi h1, hf1 j hj h2]; ring
      · rw [addConst_eval, hf1 i hi h1, hf1 j hj h2, hf1 k hk h3]; ring

/-! ### Part 4: Lifted `SA3` Cuts & Exact Expansion -/

/-- Degree-≤2 literal multiplier `1`, `L(u, s₁)`, or `L(u, s₁) * L(v, s₂)`, where
`L(u, false) = x_u` and `L(u, true) = 1 - x_u`. -/
inductive LitMul where
  | one : LitMul
  | lit1 : Nat → Bool → LitMul
  | lit2 : Nat → Bool → Nat → Bool → LitMul
  deriving Repr, DecidableEq

/-- An individual valid `SA3` cut (`g(x) ≤ 0` on every valid `(3, k)`-coloring):
- `orth3 a s₁ b s₂ c s₃`: `-(L(a, s₁) * L(b, s₂) * L(c, s₃)) ≤ 0`
- `kap a d m`: `M(x) * (1 - ∑_{j=0}^{k-1} x_{a + j*d}) ≤ 0`
- `ap3 a d m`: `M(x) * (x_a + x_{a+d} + x_{a+2*d} - 2) ≤ 0`
- `zpair a b m`: `M(x) * (x_a + x_b - 1) ≤ 0` (when `isZeroPair N f1Mask a b = true`)
- `fix idx val`: `(if val then 1 - x_idx else x_idx) ≤ 0` -/
inductive SA3Cut where
  | orth3 : Nat → Bool → Nat → Bool → Nat → Bool → SA3Cut
  | kap : Nat → Nat → LitMul → SA3Cut
  | ap3 : Nat → Nat → LitMul → SA3Cut
  | zpair : Nat → Nat → LitMul → SA3Cut
  | fix : Nat → Bool → SA3Cut
  deriving Repr, DecidableEq

def evalLit (x : Nat → Int) (u : Nat) (neg : Bool) : Int :=
  if neg then 1 - x u else x u

def evalLitMul (x : Nat → Int) : LitMul → Int
  | .one => 1
  | .lit1 u s => evalLit x u s
  | .lit2 u s1 v s2 => evalLit x u s1 * evalLit x v s2

def litMulValid (N : Nat) : LitMul → Bool
  | .one => true
  | .lit1 u _ => decide (u < N)
  | .lit2 u _ v _ => decide (u < N ∧ v < N)

def cutValid (N k f1Mask f0Mask : Nat) : SA3Cut → Bool
  | .orth3 a _ b _ c _ => decide (a < N ∧ b < N ∧ c < N)
  | .kap a d m => decide (0 < d ∧ 1 ≤ k ∧ a + (k - 1) * d < N) && litMulValid N m
  | .ap3 a d m => decide (0 < d ∧ a + 2 * d < N) && litMulValid N m
  | .zpair a b m => decide (a < N ∧ b < N) && isZeroPair N f1Mask a b && litMulValid N m
  | .fix idx val => decide (idx < N) && (if val then f1Mask.testBit idx else f0Mask.testBit idx)

/-- Add `c * evalLitMul x m` into `acc`. -/
def addLitMulConst (N shift f1Mask f0Mask : Nat) (acc : PolyAcc) (m : LitMul) (c : Int) : PolyAcc :=
  match m with
  | .one => { acc with const := acc.const + c }
  | .lit1 u false => addMonoReduced N shift f1Mask f0Mask acc u u u c
  | .lit1 u true =>
    let acc1 := { acc with const := acc.const + c }
    addMonoReduced N shift f1Mask f0Mask acc1 u u u (-c)
  | .lit2 u false v false => addMonoReduced N shift f1Mask f0Mask acc u u v c
  | .lit2 u false v true =>
    let acc1 := addMonoReduced N shift f1Mask f0Mask acc u u u c
    addMonoReduced N shift f1Mask f0Mask acc1 u u v (-c)
  | .lit2 u true v false =>
    let acc1 := addMonoReduced N shift f1Mask f0Mask acc v v v c
    addMonoReduced N shift f1Mask f0Mask acc1 u u v (-c)
  | .lit2 u true v true =>
    let acc1 := { acc with const := acc.const + c }
    let acc2 := addMonoReduced N shift f1Mask f0Mask acc1 u u u (-c)
    let acc3 := addMonoReduced N shift f1Mask f0Mask acc2 v v v (-c)
    addMonoReduced N shift f1Mask f0Mask acc3 u u v c

/-- Add `c * evalLitMul x m * x t` into `acc`. -/
def addLitMulVar (N shift f1Mask f0Mask : Nat) (acc : PolyAcc) (m : LitMul) (t : Nat) (c : Int) : PolyAcc :=
  match m with
  | .one => addMonoReduced N shift f1Mask f0Mask acc t t t c
  | .lit1 u false => addMonoReduced N shift f1Mask f0Mask acc u u t c
  | .lit1 u true =>
    let acc1 := addMonoReduced N shift f1Mask f0Mask acc t t t c
    addMonoReduced N shift f1Mask f0Mask acc1 u u t (-c)
  | .lit2 u false v false => addMonoReduced N shift f1Mask f0Mask acc u v t c
  | .lit2 u false v true =>
    let acc1 := addMonoReduced N shift f1Mask f0Mask acc u u t c
    addMonoReduced N shift f1Mask f0Mask acc1 u v t (-c)
  | .lit2 u true v false =>
    let acc1 := addMonoReduced N shift f1Mask f0Mask acc v v t c
    addMonoReduced N shift f1Mask f0Mask acc1 u v t (-c)
  | .lit2 u true v true =>
    let acc1 := addMonoReduced N shift f1Mask f0Mask acc t t t c
    let acc2 := addMonoReduced N shift f1Mask f0Mask acc1 u u t (-c)
    let acc3 := addMonoReduced N shift f1Mask f0Mask acc2 v v t (-c)
    addMonoReduced N shift f1Mask f0Mask acc3 u v t c

/-- Add `∑_{j=0}^{rem-1} c * evalLitMul x m * x_{cur + j*d}` into `acc`. -/
def addAPVars (N shift f1Mask f0Mask : Nat) (m : LitMul) (d : Nat) (c : Int) :
    Nat → Nat → PolyAcc → PolyAcc
  | 0, _, acc => acc
  | rem + 1, cur, acc =>
    addAPVars N shift f1Mask f0Mask m d c rem (cur + d)
      (addLitMulVar N shift f1Mask f0Mask acc m cur c)

/-- Add `w * g_cut(x)` into `acc`. -/
def addWeightedCut (N shift k f1Mask f0Mask : Nat) (acc : PolyAcc) (w : Nat) (cut : SA3Cut) : PolyAcc :=
  let wi : Int := (w : Int)
  match cut with
  | .orth3 a s1 b s2 c false =>
    addLitMulVar N shift f1Mask f0Mask acc (.lit2 a s1 b s2) c (-wi)
  | .orth3 a s1 b s2 c true =>
    let acc1 := addLitMulConst N shift f1Mask f0Mask acc (.lit2 a s1 b s2) (-wi)
    addLitMulVar N shift f1Mask f0Mask acc1 (.lit2 a s1 b s2) c wi
  | .kap a d m =>
    let acc1 := addLitMulConst N shift f1Mask f0Mask acc m wi
    addAPVars N shift f1Mask f0Mask m d (-wi) k a acc1
  | .ap3 a d m =>
    let acc1 := addLitMulConst N shift f1Mask f0Mask acc m (-(2 * wi))
    let acc2 := addLitMulVar N shift f1Mask f0Mask acc1 m a wi
    let acc3 := addLitMulVar N shift f1Mask f0Mask acc2 m (a + d) wi
    addLitMulVar N shift f1Mask f0Mask acc3 m (a + 2 * d) wi
  | .zpair a b m =>
    let acc1 := addLitMulConst N shift f1Mask f0Mask acc m (-wi)
    let acc2 := addLitMulVar N shift f1Mask f0Mask acc1 m a wi
    addLitMulVar N shift f1Mask f0Mask acc2 m b wi
  | .fix idx true =>
    let acc1 := { acc with const := acc.const + wi }
    addMonoReduced N shift f1Mask f0Mask acc1 idx idx idx (-wi)
  | .fix idx false =>
    addMonoReduced N shift f1Mask f0Mask acc idx idx idx wi

/-- Accumulate a list of weighted cuts into `acc`. -/
def accumCert (N shift k f1Mask f0Mask : Nat) : List (Nat × SA3Cut) → PolyAcc → PolyAcc
  | [], acc => acc
  | (w, cut) :: rest, acc =>
    accumCert N shift k f1Mask f0Mask rest (addWeightedCut N shift k f1Mask f0Mask acc w cut)

/-- Top-level Boolean certificate verifier checked by `decide +kernel`. -/
def verifyCert (N k shift f1Mask f0Mask : Nat) (cert : List (Nat × SA3Cut)) : Bool :=
  decide (N ≤ 2 ^ shift) &&
    cert.all (fun wc => cutValid N k f1Mask f0Mask wc.2) &&
    let acc := accumCert N shift k f1Mask f0Mask cert PolyAcc.zero
    decide (0 < acc.const + negSumTree acc.monos)

/-! ### Part 5: Soundness Proofs for `verifyCert` -/

lemma evalLit_nonneg (x : Nat → Int) (hbin : ∀ t, x t = 0 ∨ x t = 1) (u : Nat) (s : Bool) :
    0 ≤ evalLit x u s := by
  unfold evalLit
  rcases hbin u with h | h <;> cases s <;> simp [h]

lemma evalLitMul_nonneg (x : Nat → Int) (hbin : ∀ t, x t = 0 ∨ x t = 1) (m : LitMul) :
    0 ≤ evalLitMul x m := by
  cases m with
  | one => simp [evalLitMul]
  | lit1 u s => exact evalLit_nonneg x hbin u s
  | lit2 u s1 v s2 =>
    exact mul_nonneg (evalLit_nonneg x hbin u s1) (evalLit_nonneg x hbin v s2)

lemma hasDepth_addLitMulConst (N shift f1Mask f0Mask : Nat) (acc : PolyAcc)
    (m : LitMul) (c : Int) (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addLitMulConst N shift f1Mask f0Mask acc m c).monos := by
  cases m with
  | one => exact hacc
  | lit1 u s =>
    cases s
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc
  | lit2 u s1 v s2 =>
    cases s1 <;> cases s2
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
        (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc)
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
        (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc)
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
        (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
          (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc))

lemma hasDepth_addLitMulVar (N shift f1Mask f0Mask : Nat) (acc : PolyAcc)
    (m : LitMul) (t : Nat) (c : Int) (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addLitMulVar N shift f1Mask f0Mask acc m t c).monos := by
  cases m with
  | one => exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc
  | lit1 u s =>
    cases s
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
        (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc)
  | lit2 u s1 v s2 =>
    cases s1 <;> cases s2
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
        (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc)
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
        (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc)
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
        (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
          (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _
            (hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc)))

lemma evalPolyAcc_addLitMulConst {N shift f1Mask f0Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hf0 : ∀ t < N, f0Mask.testBit t = true → x t = 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N → x a * x (a + d) * x (a + 2 * d) = 0)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos)
    (m : LitMul) (hm : litMulValid N m = true) (c : Int) :
    evalPolyAcc (2 ^ shift) x (addLitMulConst N shift f1Mask f0Mask acc m c) =
      evalPolyAcc (2 ^ shift) x acc + c * evalLitMul x m := by
  cases m with
  | one =>
    simp only [addLitMulConst, evalLitMul, evalPolyAcc]
    ring
  | lit1 u s =>
    have hu : u < N := by simpa [litMulValid] using hm
    have hidU := bin_sq x hbin u
    cases s
    · simp only [addLitMulConst, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hu hu hu c, hidU, hidU]
    · simp only [addLitMulConst, evalLitMul, evalLit, ↓reduceIte]
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3
        { acc with const := acc.const + c } hacc hu hu hu (-c),
        addConst_eval, hidU, hidU]
      ring
  | lit2 u s1 v s2 =>
    have huv : u < N ∧ v < N := by simpa [litMulValid] using hm
    have hu := huv.1
    have hv := huv.2
    have hidU := bin_sq x hbin u
    have hidV := bin_sq x hbin v
    cases s1 <;> cases s2
    · simp only [addLitMulConst, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hu hu hv c, hidU]
    · simp only [addLitMulConst, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      have hd1 := hasDepth_addMonoReduced N shift f1Mask f0Mask acc u u u c hacc
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd1 hu hu hv (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hu hu hu c, hidU, hidU]
      ring
    · simp only [addLitMulConst, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      have hd1 := hasDepth_addMonoReduced N shift f1Mask f0Mask acc v v v c hacc
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd1 hu hu hv (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hv hv hv c, hidU, hidV, hidV]
      ring
    · simp only [addLitMulConst, evalLitMul, evalLit, ↓reduceIte]
      have hd2 := hasDepth_addMonoReduced N shift f1Mask f0Mask
        { acc with const := acc.const + c } u u u (-c) hacc
      have hd3 := hasDepth_addMonoReduced N shift f1Mask f0Mask _ v v v (-c) hd2
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd3 hu hu hv c,
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd2 hv hv hv (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3
          { acc with const := acc.const + c } hacc hu hu hu (-c),
        addConst_eval, hidU, hidU, hidV, hidV]
      ring

lemma evalPolyAcc_addLitMulVar {N shift f1Mask f0Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hf0 : ∀ t < N, f0Mask.testBit t = true → x t = 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N → x a * x (a + d) * x (a + 2 * d) = 0)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos)
    (m : LitMul) (hm : litMulValid N m = true) {t : Nat} (ht : t < N) (c : Int) :
    evalPolyAcc (2 ^ shift) x (addLitMulVar N shift f1Mask f0Mask acc m t c) =
      evalPolyAcc (2 ^ shift) x acc + c * evalLitMul x m * x t := by
  have hidT := bin_sq x hbin t
  cases m with
  | one =>
    simp only [addLitMulVar, evalLitMul]
    rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc ht ht ht c, hidT, hidT]
    ring
  | lit1 u s =>
    have hu : u < N := by simpa [litMulValid] using hm
    have hidU := bin_sq x hbin u
    cases s
    · simp only [addLitMulVar, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hu hu ht c, hidU]
      ring
    · simp only [addLitMulVar, evalLitMul, evalLit, ↓reduceIte]
      have hd1 := hasDepth_addMonoReduced N shift f1Mask f0Mask acc t t t c hacc
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd1 hu hu ht (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc ht ht ht c, hidU, hidT, hidT]
      ring
  | lit2 u s1 v s2 =>
    have huv : u < N ∧ v < N := by simpa [litMulValid] using hm
    have hu := huv.1
    have hv := huv.2
    have hidU := bin_sq x hbin u
    have hidV := bin_sq x hbin v
    cases s1 <;> cases s2
    · simp only [addLitMulVar, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hu hv ht c]
      ring
    · simp only [addLitMulVar, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      have hd1 := hasDepth_addMonoReduced N shift f1Mask f0Mask acc u u t c hacc
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd1 hu hv ht (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hu hu ht c, hidU]
      ring
    · simp only [addLitMulVar, evalLitMul, evalLit, Bool.false_eq_true, ↓reduceIte]
      have hd1 := hasDepth_addMonoReduced N shift f1Mask f0Mask acc v v t c hacc
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd1 hu hv ht (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hv hv ht c, hidV]
      ring
    · simp only [addLitMulVar, evalLitMul, evalLit, ↓reduceIte]
      have hd1 := hasDepth_addMonoReduced N shift f1Mask f0Mask acc t t t c hacc
      have hd2 := hasDepth_addMonoReduced N shift f1Mask f0Mask _ u u t (-c) hd1
      have hd3 := hasDepth_addMonoReduced N shift f1Mask f0Mask _ v v t (-c) hd2
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd3 hu hv ht c,
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd2 hv hv ht (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 _ hd1 hu hu ht (-c),
        evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc ht ht ht c,
        hidU, hidV, hidT, hidT]
      ring

lemma hasDepth_addAPVars (N shift f1Mask f0Mask : Nat) (m : LitMul) (d : Nat) (c : Int)
    (rem cur : Nat) (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addAPVars N shift f1Mask f0Mask m d c rem cur acc).monos := by
  induction rem generalizing cur acc with
  | zero => exact hacc
  | succ rem ih =>
    exact ih (cur + d) _ (hasDepth_addLitMulVar N shift f1Mask f0Mask acc m cur c hacc)

lemma evalPolyAcc_addAPVars {N shift f1Mask f0Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hf0 : ∀ t < N, f0Mask.testBit t = true → x t = 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N → x a * x (a + d) * x (a + 2 * d) = 0)
    (m : LitMul) (hm : litMulValid N m = true) (d : Nat) (c : Int)
    (rem cur : Nat) (hbound : ∀ j < rem, cur + j * d < N)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos) :
    evalPolyAcc (2 ^ shift) x (addAPVars N shift f1Mask f0Mask m d c rem cur acc) =
      evalPolyAcc (2 ^ shift) x acc +
        c * evalLitMul x m * ∑ j ∈ Finset.range rem, x (cur + j * d) := by
  induction rem generalizing cur acc with
  | zero =>
    simp [addAPVars]
  | succ rem ih =>
    have hcur : cur < N := by
      simpa using hbound 0 (Nat.zero_lt_succ rem)
    have hbound' : ∀ j < rem, (cur + d) + j * d < N := by
      intro j hj
      have h := hbound (j + 1) (Nat.succ_lt_succ hj)
      have heq : (cur + d) + j * d = cur + (j + 1) * d := by ring
      rwa [heq]
    have hd1 := hasDepth_addLitMulVar N shift f1Mask f0Mask acc m cur c hacc
    rw [addAPVars, ih (cur + d) hbound' _ hd1,
      evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 acc hacc m hm hcur c,
      Finset.sum_range_succ']
    have hsum_eq : ∑ j ∈ Finset.range rem, x (cur + d + j * d) =
        ∑ j ∈ Finset.range rem, x (cur + (j + 1) * d) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ring
    rw [hsum_eq]
    simp only [Nat.zero_mul, Nat.add_zero]
    ring

lemma hasDepth_addWeightedCut (N shift k f1Mask f0Mask : Nat) (acc : PolyAcc) (w : Nat)
    (cut : SA3Cut) (hacc : HasDepth (3 * shift) acc.monos) :
    HasDepth (3 * shift) (addWeightedCut N shift k f1Mask f0Mask acc w cut).monos := by
  cases cut with
  | orth3 a s1 b s2 c s3 =>
    cases s3
    · exact hasDepth_addLitMulVar _ _ _ _ _ _ _ _ hacc
    · exact hasDepth_addLitMulVar _ _ _ _ _ _ _ _ (hasDepth_addLitMulConst _ _ _ _ _ _ _ hacc)
  | kap a d m =>
    exact hasDepth_addAPVars _ _ _ _ _ _ _ _ _ _ (hasDepth_addLitMulConst _ _ _ _ _ _ _ hacc)
  | ap3 a d m =>
    exact hasDepth_addLitMulVar _ _ _ _ _ _ _ _
      (hasDepth_addLitMulVar _ _ _ _ _ _ _ _
        (hasDepth_addLitMulVar _ _ _ _ _ _ _ _ (hasDepth_addLitMulConst _ _ _ _ _ _ _ hacc)))
  | zpair a b m =>
    exact hasDepth_addLitMulVar _ _ _ _ _ _ _ _
      (hasDepth_addLitMulVar _ _ _ _ _ _ _ _ (hasDepth_addLitMulConst _ _ _ _ _ _ _ hacc))
  | fix idx val =>
    cases val
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc
    · exact hasDepth_addMonoReduced _ _ _ _ _ _ _ _ _ hacc

lemma evalPolyAcc_addWeightedCut_le {N k shift f1Mask f0Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hf0 : ∀ t < N, f0Mask.testBit t = true → x t = 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N → x a * x (a + d) * x (a + 2 * d) = 0)
    (hnok : ∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
      1 ≤ ∑ j ∈ Finset.range k, x (a + j * d))
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos)
    (w : Nat) (cut : SA3Cut) (hcut : cutValid N k f1Mask f0Mask cut = true) :
    evalPolyAcc (2 ^ shift) x (addWeightedCut N shift k f1Mask f0Mask acc w cut) ≤
      evalPolyAcc (2 ^ shift) x acc := by
  have hw : (0 : Int) ≤ (w : Int) := Int.natCast_nonneg w
  cases cut with
  | orth3 a s1 b s2 c s3 =>
    have habc : a < N ∧ b < N ∧ c < N := by simpa [cutValid] using hcut
    have hm : litMulValid N (.lit2 a s1 b s2) = true := by
      simp [litMulValid, habc.1, habc.2.1]
    have hM : 0 ≤ evalLitMul x (.lit2 a s1 b s2) := evalLitMul_nonneg x hbin _
    have hWM : 0 ≤ (w : Int) * evalLitMul x (.lit2 a s1 b s2) := mul_nonneg hw hM
    have hxc : 0 ≤ x c ∧ x c ≤ 1 := by rcases hbin c with h | h <;> simp [h]
    cases s3
    · simp only [addWeightedCut]
      rw [evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 acc hacc
        (.lit2 a s1 b s2) hm habc.2.2 (-(w : Int))]
      nlinarith
    · simp only [addWeightedCut]
      have hd1 := hasDepth_addLitMulConst N shift f1Mask f0Mask acc (.lit2 a s1 b s2) (-(w : Int)) hacc
      rw [evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 _ hd1
        (.lit2 a s1 b s2) hm habc.2.2 (w : Int),
        evalPolyAcc_addLitMulConst x hN hbin hf1 hf0 hno3 acc hacc
        (.lit2 a s1 b s2) hm (-(w : Int))]
      nlinarith
  | kap a d m =>
    simp only [cutValid, Bool.and_eq_true, decide_eq_true_eq] at hcut
    rcases hcut with ⟨⟨hd, hk1, hbound⟩, hm⟩
    have hM : 0 ≤ evalLitMul x m := evalLitMul_nonneg x hbin m
    have hWM : 0 ≤ (w : Int) * evalLitMul x m := mul_nonneg hw hM
    have hhit : 1 ≤ ∑ j ∈ Finset.range k, x (a + j * d) := hnok a d hd hk1 hbound
    have hAPb : ∀ j < k, a + j * d < N := by
      intro j hj
      have hjle : j ≤ k - 1 := by omega
      have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hjle
      omega
    simp only [addWeightedCut]
    have hd1 := hasDepth_addLitMulConst N shift f1Mask f0Mask acc m (w : Int) hacc
    rw [evalPolyAcc_addAPVars x hN hbin hf1 hf0 hno3 m hm d (-(w : Int)) k a hAPb _ hd1,
      evalPolyAcc_addLitMulConst x hN hbin hf1 hf0 hno3 acc hacc m hm (w : Int)]
    nlinarith
  | ap3 a d m =>
    simp only [cutValid, Bool.and_eq_true, decide_eq_true_eq] at hcut
    rcases hcut with ⟨⟨hd, hbound⟩, hm⟩
    have ha : a < N := by omega
    have had : a + d < N := by omega
    have ha2d : a + 2 * d < N := hbound
    have hM : 0 ≤ evalLitMul x m := evalLitMul_nonneg x hbin m
    have hWM : 0 ≤ (w : Int) * evalLitMul x m := mul_nonneg hw hM
    have hprod0 : x a * x (a + d) * x (a + 2 * d) = 0 := hno3 a d hd hbound
    have hsum2 : x a + x (a + d) + x (a + 2 * d) ≤ 2 := by
      rcases hbin a with h1 | h1 <;> rcases hbin (a + d) with h2 | h2 <;>
        rcases hbin (a + 2 * d) with h3 | h3 <;> simp_all
    simp only [addWeightedCut]
    have hd1 := hasDepth_addLitMulConst N shift f1Mask f0Mask acc m (-(2 * (w : Int))) hacc
    have hd2 := hasDepth_addLitMulVar N shift f1Mask f0Mask _ m a (w : Int) hd1
    have hd3 := hasDepth_addLitMulVar N shift f1Mask f0Mask _ m (a + d) (w : Int) hd2
    rw [evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 _ hd3 m hm ha2d (w : Int),
      evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 _ hd2 m hm had (w : Int),
      evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 _ hd1 m hm ha (w : Int),
      evalPolyAcc_addLitMulConst x hN hbin hf1 hf0 hno3 acc hacc m hm (-(2 * (w : Int)))]
    nlinarith
  | zpair a b m =>
    simp only [cutValid, Bool.and_eq_true, decide_eq_true_eq] at hcut
    rcases hcut with ⟨⟨⟨ha, hb⟩, hzp⟩, hm⟩
    have hM : 0 ≤ evalLitMul x m := evalLitMul_nonneg x hbin m
    have hWM : 0 ≤ (w : Int) * evalLitMul x m := mul_nonneg hw hM
    have hprod0 : x a * x b = 0 := zeroPair_prod_zero x hf1 hno3 ha hb hzp
    have hsum1 : x a + x b ≤ 1 := by
      rcases hbin a with h1 | h1 <;> rcases hbin b with h2 | h2 <;> simp_all
    simp only [addWeightedCut]
    have hd1 := hasDepth_addLitMulConst N shift f1Mask f0Mask acc m (-(w : Int)) hacc
    have hd2 := hasDepth_addLitMulVar N shift f1Mask f0Mask _ m a (w : Int) hd1
    rw [evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 _ hd2 m hm hb (w : Int),
      evalPolyAcc_addLitMulVar x hN hbin hf1 hf0 hno3 _ hd1 m hm ha (w : Int),
      evalPolyAcc_addLitMulConst x hN hbin hf1 hf0 hno3 acc hacc m hm (-(w : Int))]
    nlinarith
  | fix idx val =>
    simp only [cutValid, Bool.and_eq_true, decide_eq_true_eq] at hcut
    rcases hcut with ⟨hidx, hbit⟩
    have hid := bin_sq x hbin idx
    cases val
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbit
      have hfx : x idx = 0 := hf0 idx hidx hbit
      simp only [addWeightedCut]
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3 acc hacc hidx hidx hidx (w : Int),
        hid, hid, hfx]
      simp
    · simp only [↓reduceIte] at hbit
      have hfx : x idx = 1 := hf1 idx hidx hbit
      simp only [addWeightedCut]
      rw [evalPolyAcc_addMonoReduced x hN hbin hf1 hf0 hno3
        { acc with const := acc.const + (w : Int) } hacc hidx hidx hidx (-(w : Int)),
        addConst_eval, hid, hid, hfx]
      simp

lemma evalPolyAcc_accumCert_le {N k shift f1Mask f0Mask : Nat} (x : Nat → Int)
    (hN : N ≤ 2 ^ shift)
    (hbin : ∀ t, x t = 0 ∨ x t = 1)
    (hf1 : ∀ t < N, f1Mask.testBit t = true → x t = 1)
    (hf0 : ∀ t < N, f0Mask.testBit t = true → x t = 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N → x a * x (a + d) * x (a + 2 * d) = 0)
    (hnok : ∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
      1 ≤ ∑ j ∈ Finset.range k, x (a + j * d))
    (cert : List (Nat × SA3Cut))
    (hvalid : cert.all (fun wc => cutValid N k f1Mask f0Mask wc.2) = true)
    (acc : PolyAcc) (hacc : HasDepth (3 * shift) acc.monos) :
    evalPolyAcc (2 ^ shift) x (accumCert N shift k f1Mask f0Mask cert acc) ≤
      evalPolyAcc (2 ^ shift) x acc := by
  induction cert generalizing acc with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, cut⟩
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    have hstep := evalPolyAcc_addWeightedCut_le x hN hbin hf1 hf0 hno3 hnok acc hacc w cut hvalid.1
    have hdepth := hasDepth_addWeightedCut N shift k f1Mask f0Mask acc w cut hacc
    have htail := ih hvalid.2 (addWeightedCut N shift k f1Mask f0Mask acc w cut) hdepth
    exact le_trans htail hstep

/-- **Core Soundness Theorem (`SA3` Farkas Unsatisfiability)**:
If `verifyCert N k shift f1Mask f0Mask cert = true`, then NO 2-coloring of `{1, ..., N}` agreeing
with `(f1Mask, f0Mask)` can simultaneously avoid Red 3-APs and Blue `k`-APs. -/
theorem sa3_farkas_unsat
    (N k shift f1Mask f0Mask : Nat) (cert : List (Nat × SA3Cut))
    (hcert : verifyCert N k shift f1Mask f0Mask cert = true)
    (f : Nat → Fin 2)
    (hf1 : ∀ i < N, f1Mask.testBit i = true → f (i + 1) = 0)
    (hf0 : ∀ i < N, f0Mask.testBit i = true → f (i + 1) ≠ 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N →
      ¬ (f (a + 1) = 0 ∧ f (a + d + 1) = 0 ∧ f (a + 2 * d + 1) = 0))
    (hnok : ∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
      ¬ (∀ j : Nat, j < k → f (a + j * d + 1) = 1)) :
    False := by
  simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hN, hvalid⟩, hgap⟩
  let x : Nat → Int := fun i => if f (i + 1) = 0 then 1 else 0
  have hbin : ∀ t, x t = 0 ∨ x t = 1 := by
    intro t
    dsimp [x]
    split <;> simp
  have hf1' : ∀ t < N, f1Mask.testBit t = true → x t = 1 := by
    intro t ht hbit
    simp [x, hf1 t ht hbit]
  have hf0' : ∀ t < N, f0Mask.testBit t = true → x t = 0 := by
    intro t ht hbit
    simp [x, hf0 t ht hbit]
  have hno3' : ∀ a d : Nat, 0 < d → a + 2 * d < N → x a * x (a + d) * x (a + 2 * d) = 0 := by
    intro a d hd hbound
    by_contra hne
    have h1 : f (a + 1) = 0 := by
      by_contra h
      have : x a = 0 := by simp [x, h]
      simp [this] at hne
    have h2 : f (a + d + 1) = 0 := by
      by_contra h
      have : x (a + d) = 0 := by simp [x, h]
      simp [this] at hne
    have h3 : f (a + 2 * d + 1) = 0 := by
      by_contra h
      have : x (a + 2 * d) = 0 := by simp [x, h]
      simp [this] at hne
    exact hno3 a d hd hbound ⟨h1, h2, h3⟩
  have hnok' : ∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
      1 ≤ ∑ j ∈ Finset.range k, x (a + j * d) := by
    intro a d hd hk1 hbound
    have hex : ∃ j ∈ Finset.range k, x (a + j * d) = 1 := by
      by_contra hall
      push Not at hall
      apply hnok a d hd hk1 hbound
      intro j hj
      have hxj : x (a + j * d) ≠ 1 := hall j (Finset.mem_range.mpr hj)
      have hne0 : f (a + j * d + 1) ≠ 0 := by
        intro h0
        apply hxj
        simp [x, h0]
      have hv := (f (a + j * d + 1)).isLt
      exact Fin.ext (by omega)
    rcases hex with ⟨j0, hj0, hxj0⟩
    have hle : x (a + j0 * d) ≤ ∑ j ∈ Finset.range k, x (a + j * d) :=
      Finset.single_le_sum (f := fun j => x (a + j * d))
        (fun j _ => by rcases hbin (a + j * d) with h | h <;> linarith) hj0
    linarith
  set acc := accumCert N shift k f1Mask f0Mask cert PolyAcc.zero
  have hacc_le : evalPolyAcc (2 ^ shift) x acc ≤ 0 := by
    have h := evalPolyAcc_accumCert_le x hN hbin hf1' hf0' hno3' hnok' cert hvalid
      PolyAcc.zero (hasDepth_empty (3 * shift))
    simpa [acc, evalPolyAcc, PolyAcc.zero, evalTree] using h
  have hmon : ∀ key, 0 ≤ monVal (2 ^ shift) x key ∧ monVal (2 ^ shift) x key ≤ 1 := by
    intro key
    unfold monVal
    rcases hbin (key % 2 ^ shift) with h1 | h1 <;>
      rcases hbin ((key / 2 ^ shift) % 2 ^ shift) with h2 | h2 <;>
      rcases hbin (key / (2 ^ shift * 2 ^ shift)) with h3 | h3 <;>
      simp [h1, h2, h3]
  have htree_le := negSumTree_le_evalTree (monVal (2 ^ shift) x) hmon acc.monos
  simp only [evalPolyAcc] at hacc_le
  linarith

/-! ### Part 6: Tiny-Tree `SA3` Farkas B&B with UCP & Palindromic Mirror Symmetry -/

/-- Elementary unit-clause propagation steps (3-AP force-0, `k`-AP force-1, direct conflict). -/
inductive UCPStep where
  | force0 : Nat → Nat → Nat → UCPStep
  | force1 : Nat → Nat → Nat → UCPStep
  | conflict3 : Nat → Nat → UCPStep
  | conflictK : Nat → Nat → UCPStep
  deriving Repr, DecidableEq

/-- Execute a single UCP step. Returns `some (f1', f0', isConflict)` if valid, `none` otherwise. -/
def stepUCP (N k f1 f0 : Nat) : UCPStep → Option (Nat × Nat × Bool)
  | .force0 a d pos =>
    if decide (0 < d ∧ a + 2 * d < N) then
      if pos == 0 && f1.testBit (a + d) && f1.testBit (a + 2 * d) then
        some (f1, f0 ||| (1 <<< a), false)
      else if pos == 1 && f1.testBit a && f1.testBit (a + 2 * d) then
        some (f1, f0 ||| (1 <<< (a + d)), false)
      else if pos == 2 && f1.testBit a && f1.testBit (a + d) then
        some (f1, f0 ||| (1 <<< (a + 2 * d)), false)
      else none
    else none
  | .force1 a d pos =>
    if decide (0 < d ∧ 1 ≤ k ∧ a + (k - 1) * d < N ∧ pos < k) &&
        (List.range k).all (fun j => j == pos || f0.testBit (a + j * d)) then
      some (f1 ||| (1 <<< (a + pos * d)), f0, false)
    else none
  | .conflict3 a d =>
    if decide (0 < d ∧ a + 2 * d < N) &&
        f1.testBit a && f1.testBit (a + d) && f1.testBit (a + 2 * d) then
      some (f1, f0, true)
    else none
  | .conflictK a d =>
    if decide (0 < d ∧ 1 ≤ k ∧ a + (k - 1) * d < N) &&
        (List.range k).all (fun j => f0.testBit (a + j * d)) then
      some (f1, f0, true)
    else none

/-- Execute a list of UCP steps sequentially, stopping early on conflict. -/
def runUCP (N k : Nat) : List UCPStep → Nat → Nat → Option (Nat × Nat × Bool)
  | [], f1, f0 => some (f1, f0, false)
  | st :: rest, f1, f0 =>
    match stepUCP N k f1 f0 st with
    | none => none
    | some (f1', f0', true) => some (f1', f0', true)
    | some (f1', f0', false) => runUCP N k rest f1' f0'

/-- Check whether bitmask `m` is palindromically mirror-symmetric on `{0, ..., N - 1}`. -/
def isMirrorSym (N m : Nat) : Bool :=
  (List.range N).all fun i => m.testBit i == m.testBit (N - 1 - i)

/-- Branch-and-Bound tree whose leaves are exact-integer `SA3` Farkas certificates or UCP conflicts,
with optional palindromic mirror-pair symmetry splits. -/
inductive SA3ProofTree where
  | leafFarkas : List UCPStep → List (Nat × SA3Cut) → SA3ProofTree
  | leafUCP : List UCPStep → SA3ProofTree
  | branch : List UCPStep → Nat → SA3ProofTree → SA3ProofTree → SA3ProofTree
  | mirrorPair : List UCPStep → Nat → Nat →
      SA3ProofTree → SA3ProofTree → SA3ProofTree → SA3ProofTree
  deriving Repr, DecidableEq

/-- Recursive Boolean verifier for an `SA3` Farkas proof tree. -/
def verifyProofTree (N k shift f1 f0 : Nat) : SA3ProofTree → Bool
  | .leafFarkas ucp cert =>
    match runUCP N k ucp f1 f0 with
    | some (f1', f0', false) => verifyCert N k shift f1' f0' cert
    | some (_, _, true) => true
    | none => false
  | .leafUCP ucp =>
    match runUCP N k ucp f1 f0 with
    | some (_, _, true) => true
    | _ => false
  | .branch ucp idx tTrue tFalse =>
    match runUCP N k ucp f1 f0 with
    | some (_, _, true) => true
    | some (f1', f0', false) =>
      decide (idx < N) &&
        verifyProofTree N k shift (f1' ||| (1 <<< idx)) f0' tTrue &&
        verifyProofTree N k shift f1' (f0' ||| (1 <<< idx)) tFalse
    | none => false
  | .mirrorPair ucp u v t11 t00 t10 =>
    match runUCP N k ucp f1 f0 with
    | some (_, _, true) => true
    | some (f1', f0', false) =>
      decide (u < N ∧ v < N ∧ u + v + 1 = N) &&
        isMirrorSym N f1' && isMirrorSym N f0' &&
        verifyProofTree N k shift (f1' ||| (1 <<< u) ||| (1 <<< v)) f0' t11 &&
        verifyProofTree N k shift f1' (f0' ||| (1 <<< u) ||| (1 <<< v)) t00 &&
        verifyProofTree N k shift (f1' ||| (1 <<< u)) (f0' ||| (1 <<< v)) t10
    | none => false

lemma testBit_or_bit (m idx i : Nat) :
    (m ||| (1 <<< idx)).testBit i = (m.testBit i || decide (idx = i)) := by
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

lemma stepUCP_sound {N k f1 f0 f1' f0' : Nat} {st : UCPStep} {cf : Bool}
    (hstep : stepUCP N k f1 f0 st = some (f1', f0', cf))
    (f : Nat → Fin 2)
    (hf1 : ∀ i < N, f1.testBit i = true → f (i + 1) = 0)
    (hf0 : ∀ i < N, f0.testBit i = true → f (i + 1) ≠ 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N →
      ¬ (f (a + 1) = 0 ∧ f (a + d + 1) = 0 ∧ f (a + 2 * d + 1) = 0))
    (hnok : ∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
      ¬ (∀ j : Nat, j < k → f (a + j * d + 1) = 1)) :
    cf = false ∧
      (∀ i < N, f1'.testBit i = true → f (i + 1) = 0) ∧
      (∀ i < N, f0'.testBit i = true → f (i + 1) ≠ 0) := by
  cases st with
  | force0 a d pos =>
    simp only [stepUCP] at hstep
    split at hstep
    · rename_i hbounds
      simp only [decide_eq_true_eq] at hbounds
      rcases hbounds with ⟨hd, ha2d⟩
      split at hstep
      · rename_i hc0
        simp only [Bool.and_eq_true, beq_iff_eq] at hc0
        rcases Option.some.inj hstep with ⟨rfl, rfl, rfl⟩
        refine ⟨rfl, hf1, fun i hi hbit => ?_⟩
        rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
        rcases hbit with hbit | rfl
        · exact hf0 i hi hbit
        · intro hfa
          exact hno3 a d hd ha2d
            ⟨hfa, hf1 (a + d) (by omega) hc0.1.2, hf1 (a + 2 * d) ha2d hc0.2⟩
      · split at hstep
        · rename_i hc1
          simp only [Bool.and_eq_true, beq_iff_eq] at hc1
          rcases Option.some.inj hstep with ⟨rfl, rfl, rfl⟩
          refine ⟨rfl, hf1, fun i hi hbit => ?_⟩
          rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
          rcases hbit with hbit | rfl
          · exact hf0 i hi hbit
          · intro hfad
            exact hno3 a d hd ha2d
              ⟨hf1 a (by omega) hc1.1.2, hfad, hf1 (a + 2 * d) ha2d hc1.2⟩
        · split at hstep
          · rename_i hc2
            simp only [Bool.and_eq_true, beq_iff_eq] at hc2
            rcases Option.some.inj hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨rfl, hf1, fun i hi hbit => ?_⟩
            rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
            rcases hbit with hbit | rfl
            · exact hf0 i hi hbit
            · intro hfa2d
              exact hno3 a d hd ha2d
                ⟨hf1 a (by omega) hc2.1.2, hf1 (a + d) (by omega) hc2.2, hfa2d⟩
          · cases hstep
    · cases hstep
  | force1 a d pos =>
    simp only [stepUCP] at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hd, hk1, hbound, hpos⟩, hall⟩
      rcases Option.some.inj hstep with ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, fun i hi hbit => ?_, hf0⟩
      rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
      rcases hbit with hbit | rfl
      · exact hf1 i hi hbit
      · by_contra hne0
        apply hnok a d hd hk1 hbound
        intro j hj
        have hjlt : a + j * d < N := by
          have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        have hne : f (a + j * d + 1) ≠ 0 := by
          rcases hall j hj with rfl | hbit0
          · exact hne0
          · exact hf0 (a + j * d) hjlt hbit0
        have hv := (f (a + j * d + 1)).isLt
        exact Fin.ext (by omega)
    · cases hstep
  | conflict3 a d =>
    simp only [stepUCP] at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hd, ha2d⟩, b0⟩, b1⟩, b2⟩
      exact False.elim (hno3 a d hd ha2d
        ⟨hf1 a (by omega) b0, hf1 (a + d) (by omega) b1, hf1 (a + 2 * d) ha2d b2⟩)
    · cases hstep
  | conflictK a d =>
    simp only [stepUCP] at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcond
      rcases hcond with ⟨⟨hd, hk1, hbound⟩, hall⟩
      exfalso
      apply hnok a d hd hk1 hbound
      intro j hj
      have hjlt : a + j * d < N := by
        have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hne := hf0 (a + j * d) hjlt (hall j hj)
      have hv := (f (a + j * d + 1)).isLt
      exact Fin.ext (by omega)
    · cases hstep

lemma runUCP_sound {N k f1 f0 f1' f0' : Nat} {ucp : List UCPStep} {cf : Bool}
    (hrun : runUCP N k ucp f1 f0 = some (f1', f0', cf))
    (f : Nat → Fin 2)
    (hf1 : ∀ i < N, f1.testBit i = true → f (i + 1) = 0)
    (hf0 : ∀ i < N, f0.testBit i = true → f (i + 1) ≠ 0)
    (hno3 : ∀ a d : Nat, 0 < d → a + 2 * d < N →
      ¬ (f (a + 1) = 0 ∧ f (a + d + 1) = 0 ∧ f (a + 2 * d + 1) = 0))
    (hnok : ∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
      ¬ (∀ j : Nat, j < k → f (a + j * d + 1) = 1)) :
    cf = false ∧
      (∀ i < N, f1'.testBit i = true → f (i + 1) = 0) ∧
      (∀ i < N, f0'.testBit i = true → f (i + 1) ≠ 0) := by
  induction ucp generalizing f1 f0 with
  | nil =>
    rcases Option.some.inj hrun with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, hf1, hf0⟩
  | cons st rest ih =>
    simp only [runUCP] at hrun
    rcases hst : stepUCP N k f1 f0 st with _ | ⟨f1m, f0m, cfm⟩
    · rw [hst] at hrun; cases hrun
    · rw [hst] at hrun
      obtain ⟨hcf, hf1m, hf0m⟩ := stepUCP_sound hst f hf1 hf0 hno3 hnok
      subst hcf
      exact ih hrun hf1m hf0m

/-- **Soundness Theorem for `SA3` Proof Trees (with UCP & Palindromic Mirror Symmetry)**. -/
theorem sa3_tree_unsat
    (N k shift f1Mask f0Mask : Nat) (tree : SA3ProofTree)
    (htree : verifyProofTree N k shift f1Mask f0Mask tree = true) :
    ∀ f : Nat → Fin 2,
      (∀ i < N, f1Mask.testBit i = true → f (i + 1) = 0) →
      (∀ i < N, f0Mask.testBit i = true → f (i + 1) ≠ 0) →
      (∀ a d : Nat, 0 < d → a + 2 * d < N →
        ¬ (f (a + 1) = 0 ∧ f (a + d + 1) = 0 ∧ f (a + 2 * d + 1) = 0)) →
      (∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
        ¬ (∀ j : Nat, j < k → f (a + j * d + 1) = 1)) →
      False := by
  induction tree generalizing f1Mask f0Mask with
  | leafFarkas ucp cert =>
    intro f hf1 hf0 hno3 hnok
    simp only [verifyProofTree] at htree
    rcases hrun : runUCP N k ucp f1Mask f0Mask with _ | ⟨f1', f0', cf⟩
    · rw [hrun] at htree; cases htree
    · rw [hrun] at htree
      obtain ⟨hcf, hf1', hf0'⟩ := runUCP_sound hrun f hf1 hf0 hno3 hnok
      subst hcf
      exact sa3_farkas_unsat N k shift f1' f0' cert htree f hf1' hf0' hno3 hnok
  | leafUCP ucp =>
    intro f hf1 hf0 hno3 hnok
    simp only [verifyProofTree] at htree
    rcases hrun : runUCP N k ucp f1Mask f0Mask with _ | ⟨f1', f0', cf⟩
    · rw [hrun] at htree; cases htree
    · rw [hrun] at htree
      obtain ⟨hcf, _, _⟩ := runUCP_sound hrun f hf1 hf0 hno3 hnok
      subst hcf
      cases htree
  | branch ucp idx tTrue tFalse ihT ihF =>
    intro f hf1 hf0 hno3 hnok
    simp only [verifyProofTree] at htree
    rcases hrun : runUCP N k ucp f1Mask f0Mask with _ | ⟨f1', f0', cf⟩
    · rw [hrun] at htree; cases htree
    · rw [hrun] at htree
      obtain ⟨hcf, hf1', hf0'⟩ := runUCP_sound hrun f hf1 hf0 hno3 hnok
      subst hcf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨_, hT⟩, hF⟩
      by_cases hval : f (idx + 1) = 0
      · apply ihT (f1' ||| (1 <<< idx)) f0' hT f _ hf0' hno3 hnok
        intro i hi hbit
        rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
        rcases hbit with hbit | rfl
        · exact hf1' i hi hbit
        · exact hval
      · apply ihF f1' (f0' ||| (1 <<< idx)) hF f hf1' _ hno3 hnok
        intro i hi hbit
        rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
        rcases hbit with hbit | rfl
        · exact hf0' i hi hbit
        · exact hval
  | mirrorPair ucp u v t11 t00 t10 ih11 ih00 ih10 =>
    intro f hf1 hf0 hno3 hnok
    simp only [verifyProofTree] at htree
    rcases hrun : runUCP N k ucp f1Mask f0Mask with _ | ⟨f1', f0', cf⟩
    · rw [hrun] at htree; cases htree
    · rw [hrun] at htree
      obtain ⟨hcf, hf1', hf0'⟩ := runUCP_sound hrun f hf1 hf0 hno3 hnok
      subst hcf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htree
      rcases htree with ⟨⟨⟨⟨⟨⟨hu, hv, huv⟩, hsym1⟩, hsym0⟩, h11⟩, h00⟩, h10⟩
      by_cases hfu : f (u + 1) = 0 <;> by_cases hfv : f (v + 1) = 0
      · apply ih11 (f1' ||| (1 <<< u) ||| (1 <<< v)) f0' h11 f _ hf0' hno3 hnok
        intro i hi hbit
        rw [testBit_or_bit, testBit_or_bit, Bool.or_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, decide_eq_true_eq] at hbit
        rcases hbit with (hbit | rfl) | rfl
        · exact hf1' i hi hbit
        · exact hfu
        · exact hfv
      · apply ih10 (f1' ||| (1 <<< u)) (f0' ||| (1 <<< v)) h10 f _ _ hno3 hnok
        · intro i hi hbit
          rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
          rcases hbit with hbit | rfl
          · exact hf1' i hi hbit
          · exact hfu
        · intro i hi hbit
          rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
          rcases hbit with hbit | rfl
          · exact hf0' i hi hbit
          · exact hfv
      · -- Case (false, true): reflect f via n ↦ N + 1 - n and apply ih10!
        let f' : Nat → Fin 2 := fun n => if 1 ≤ n ∧ n ≤ N then f (N + 1 - n) else 0
        have hf'_val : ∀ i < N, f' (i + 1) = f ((N - 1 - i) + 1) := by
          intro i hi
          have hcond : 1 ≤ i + 1 ∧ i + 1 ≤ N := ⟨by omega, by omega⟩
          have heq : N + 1 - (i + 1) = N - 1 - i + 1 := by omega
          simp only [f', hcond, and_self, ↓reduceIte, heq]
        have hsym1' : ∀ i < N, f1'.testBit i = f1'.testBit (N - 1 - i) := by
          simp only [isMirrorSym, List.all_eq_true, List.mem_range, beq_iff_eq] at hsym1
          exact hsym1
        have hsym0' : ∀ i < N, f0'.testBit i = f0'.testBit (N - 1 - i) := by
          simp only [isMirrorSym, List.all_eq_true, List.mem_range, beq_iff_eq] at hsym0
          exact hsym0
        apply ih10 (f1' ||| (1 <<< u)) (f0' ||| (1 <<< v)) h10 f'
        · intro i hi hbit
          rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
          rw [hf'_val i hi]
          rcases hbit with hbit | rfl
          · rw [hsym1' i hi] at hbit
            exact hf1' (N - 1 - i) (by omega) hbit
          · have heq : N - 1 - u = v := by omega
            rw [heq]; exact hfv
        · intro i hi hbit
          rw [testBit_or_bit, Bool.or_eq_true, decide_eq_true_eq] at hbit
          rw [hf'_val i hi]
          rcases hbit with hbit | rfl
          · rw [hsym0' i hi] at hbit
            exact hf0' (N - 1 - i) (by omega) hbit
          · have heq : N - 1 - v = u := by omega
            rw [heq]; exact hfu
        · intro a d hd hbound ⟨h0, h1, h2⟩
          rw [hf'_val a (by omega)] at h0
          rw [hf'_val (a + d) (by omega)] at h1
          rw [hf'_val (a + 2 * d) hbound] at h2
          set a' := N - 1 - (a + 2 * d)
          have e1 : a' + d = N - 1 - (a + d) := by omega
          have e2 : a' + 2 * d = N - 1 - a := by omega
          exact hno3 a' d hd (by omega) ⟨h2, by rwa [e1], by rwa [e2]⟩
        · intro a d hd hk1 hbound hall
          set a' := N - 1 - (a + (k - 1) * d)
          apply hnok a' d hd hk1 (by omega)
          intro j hj
          have hjle : j ≤ k - 1 := by omega
          set j' := k - 1 - j
          have hj' : j' < k := by omega
          have hj'b : a + j' * d < N := by
            have : j' * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
            omega
          have hjj' : a' + j * d = N - 1 - (a + j' * d) := by
            have hmul : (k - 1) * d = j * d + j' * d := by
              rw [← Nat.add_mul]
              congr 1
              omega
            omega
          have hval := hall j' hj'
          rw [hf'_val (a + j' * d) hj'b] at hval
          rwa [hjj']
      · apply ih00 f1' (f0' ||| (1 <<< u) ||| (1 <<< v)) h00 f hf1' _ hno3 hnok
        intro i hi hbit
        rw [testBit_or_bit, testBit_or_bit, Bool.or_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, decide_eq_true_eq] at hbit
        rcases hbit with (hbit | rfl) | rfl
        · exact hf0' i hi hbit
        · exact hfu
        · exact hfv

/-! ### Part 7: Bridges to `good k N`, `Green14.W 3 k ≤ N`, and Exact Equality `Green14.W 3 k = N` -/

lemma good_of_no_valid_coloring (N k : Nat) (hk : 1 ≤ k)
    (hunsat : ∀ f : Nat → Fin 2,
      (∀ a d : Nat, 0 < d → a + 2 * d < N →
        ¬ (f (a + 1) = 0 ∧ f (a + d + 1) = 0 ∧ f (a + 2 * d + 1) = 0)) →
      (∀ a d : Nat, 0 < d → 1 ≤ k → a + (k - 1) * d < N →
        ¬ (∀ j : Nat, j < k → f (a + j * d + 1) = 1)) → False) :
    good k N := by
  intro f
  by_contra h
  push Not at h
  apply hunsat f
  · intro a d hd hbound ⟨h0, h1, h2⟩
    rcases h 0 (a + 1) d (by omega) hd with ⟨i, hi, hfail⟩
    simp only [↓reduceIte] at hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · exact hfail (by omega) (by simpa using h0)
    · exact hfail (by omega) (by
        have heq : a + 1 + 1 * d = a + d + 1 := by omega
        rw [heq]; exact h1)
    · exact hfail (by omega) (by
        have heq : a + 1 + 2 * d = a + 2 * d + 1 := by omega
        rw [heq]; exact h2)
  · intro a d hd _ hbound hall
    rcases h 1 (a + 1) d (by omega) hd with ⟨i, hi, hfail⟩
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at hi
    have hle : a + 1 + i * d ≤ N := by
      have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have heq : a + 1 + i * d = a + i * d + 1 := by omega
    exact hfail hle (by rw [heq]; exact hall i hi)

/-- **Zero-Branching Upper Bound (`good k N`)**: a single kernel-verified `SA3` Farkas certificate
with `f1Mask = 0, f0Mask = 0` proves `good k N`. -/
theorem good_of_sa3_cert (N k shift : Nat) (hk : 1 ≤ k) (cert : List (Nat × SA3Cut))
    (hcert : verifyCert N k shift 0 0 cert = true) :
    good k N :=
  good_of_no_valid_coloring N k hk fun f hno3 hnok =>
    sa3_farkas_unsat N k shift 0 0 cert hcert f
      (fun _ _ h => by simp at h) (fun _ _ h => by simp at h) hno3 hnok

/-- **Tiny-Tree `SA3` Upper Bound (`good k N`)**. -/
theorem good_of_sa3_tree (N k shift : Nat) (hk : 1 ≤ k) (tree : SA3ProofTree)
    (htree : verifyProofTree N k shift 0 0 tree = true) :
    good k N :=
  good_of_no_valid_coloring N k hk fun f hno3 hnok =>
    sa3_tree_unsat N k shift 0 0 tree htree f
      (fun _ _ h => by simp at h) (fun _ _ h => by simp at h) hno3 hnok

/-- Bridge from `good k N` to `N ∈ Green14.mixedMonoAPGuaranteeSet 3 k`. -/
theorem mem_guaranteeSet_of_good {k N : ℕ} (hg : good k N) :
    N ∈ Green14.mixedMonoAPGuaranteeSet 3 k := by
  intro coloring
  let f : ℕ → Fin 2 := fun n => if h : n ∈ Icc 1 N then coloring ⟨n, h⟩ else 0
  obtain ⟨b, x, d, hx, hd, hap⟩ := hg f
  have build (l : ℕ) (hl : ∀ i : ℕ, i < l → x + i * d ≤ N ∧ f (x + i * d) = b) :
      ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ z ∈ s, coloring z = b := by
    let pt : Fin l → Icc 1 N := fun i =>
      ⟨x + i.val * d, ⟨by omega, (hl i.val i.isLt).1⟩⟩
    let val : Fin l → ℕ := fun i => x + i.val * d
    have hinj : Function.Injective val := by
      intro i j hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by simpa [val] using hij))
    let s : Finset (Icc 1 N) := Finset.univ.image pt
    have hs_eq : ({(z : ℕ) | z ∈ s} : Set ℕ) = Set.range val := by
      ext z
      simp only [Set.mem_ofPred_eq, s, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨pt i, ⟨i, rfl⟩, rfl⟩
    refine ⟨s, ?_, ?_⟩
    · rw [hs_eq]
      refine ⟨x, d, ?_, ?_⟩
      · rw [ENat.card_coe_set_eq, ← Set.image_univ, hinj.encard_image]
        simp
      · ext z
        simp only [Set.mem_range, Set.mem_ofPred_eq, smul_eq_mul]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i.val, by exact_mod_cast i.isLt, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, by exact_mod_cast hi⟩, rfl⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hmem : x + i.val * d ∈ Icc 1 N := ⟨by omega, (hl i.val i.isLt).1⟩
      have hf := (hl i.val i.isLt).2
      dsimp only [f] at hf
      simp only [hmem, ↓reduceDIte] at hf
      exact hf
  fin_cases b
  · exact Or.inl (build 3 (by simpa using hap))
  · exact Or.inr (build k (by simpa using hap))

/-- **Zero-Branching Upper Bound (`Green14.W 3 k ≤ N`)**. -/
theorem W_le_of_sa3_cert (N k shift : Nat) (hk : 1 ≤ k) (cert : List (Nat × SA3Cut))
    (hcert : verifyCert N k shift 0 0 cert = true) :
    Green14.W 3 k ≤ N :=
  Nat.sInf_le (mem_guaranteeSet_of_good (good_of_sa3_cert N k shift hk cert hcert))

/-- **Tiny-Tree `SA3` Upper Bound (`Green14.W 3 k ≤ N`)**. -/
theorem W_le_of_sa3_tree (N k shift : Nat) (hk : 1 ≤ k) (tree : SA3ProofTree)
    (htree : verifyProofTree N k shift 0 0 tree = true) :
    Green14.W 3 k ≤ N :=
  Nat.sInf_le (mem_guaranteeSet_of_good (good_of_sa3_tree N k shift hk tree htree))

/-! ### Part 8: Optional Bitmask Lower-Bound Bridge (for Exact `Green14.W 3 k = N`!) -/

/-- Bit `i` of `apStarts m d j` is 1 iff `i, i + d, ..., i + j*d` are all set in bitmask `m`. -/
def apStarts (m d : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => apStarts m d j &&& (m >>> ((j + 1) * d))

/-- Check that bitmask `m` on `{0, ..., M-1}` has no `l`-term arithmetic progression. -/
def apClear (M l m : Nat) : Bool :=
  decide (m < 2 ^ M) &&
    (List.range ((M - 1) / (l - 1))).all fun d => apStarts m (d + 1) (l - 1) == 0

lemma apStarts_testBit {m d a j : Nat} (h : ∀ i ≤ j, m.testBit (a + i * d) = true) :
    (apStarts m d j).testBit a = true := by
  induction j with
  | zero =>
    simpa [apStarts] using h 0 (Nat.le_refl 0)
  | succ j ih =>
    simp only [apStarts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)), ?_⟩
    simpa [Nat.add_comm] using h (j + 1) (Nat.le_refl (j + 1))

lemma no_ap_of_apClear {M l m : Nat} (hl : 2 ≤ l) (hclr : apClear M l m = true)
    {a d : Nat} (hd : 0 < d) (hbound : a + (l - 1) * d < M) :
    ¬ (∀ i < l, m.testBit (a + i * d) = true) := by
  intro hall
  simp only [apClear, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hclr
  have hd_le : d - 1 < (M - 1) / (l - 1) := by
    have h1 : (l - 1) * d ≤ M - 1 := by omega
    have h2 : d ≤ (M - 1) / (l - 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using h1)
    omega
  have hzero := hclr.2 (d - 1) hd_le
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq] at hzero
  have hbit : (apStarts m d (l - 1)).testBit a = true :=
    apStarts_testBit fun i hi => hall i (by omega)
  rw [hzero] at hbit
  simp at hbit

lemma not_mem_guaranteeSet_of_bitmask {M k : Nat} (hk : 2 ≤ k) (redMask : Nat)
    (hred : apClear M 3 redMask = true)
    (hblue : apClear M k ((2 ^ M - 1) ^^^ redMask) = true) :
    M ∉ Green14.mixedMonoAPGuaranteeSet 3 k := by
  have hred_lt : redMask < 2 ^ M := by
    simp only [apClear, Bool.and_eq_true, decide_eq_true_eq] at hred
    exact hred.1
  intro hmem
  let coloring : Icc 1 M → Fin 2 := fun x => if redMask.testBit (x.val - 1) then 0 else 1
  have hcol := hmem coloring
  have extractAP {l : Nat} (hl : 2 ≤ l) {s : Finset (Icc 1 M)}
      (hs : ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l) :
      ∃ a d : Nat, 0 < d ∧ a + (l - 1) * d < M ∧
        ∀ i < l, ∃ z ∈ s, (z : ℕ) = a + 1 + i * d := by
    rcases hs with ⟨x, d, hcard, hset⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {x} := by
        rw [hset]
        rintro _ ⟨n, _, rfl⟩
        simp
      have hc1 : ENat.card ({(s' : ℕ) | s' ∈ s} : Set ℕ) ≤ 1 := by
        rw [ENat.card_coe_set_eq]
        exact le_trans (Set.encard_le_encard hsub) (by simp)
      rw [hcard] at hc1
      have : l ≤ 1 := by exact_mod_cast hc1
      omega
    have hmem_of : ∀ i < l, ∃ z ∈ s, (z : ℕ) = x + i * d := by
      intro i hi
      have h1 : x + i * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [hset]
        exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
      simpa using h1
    obtain ⟨z0, _, hz0⟩ := hmem_of 0 (by omega)
    obtain ⟨z1, _, hz1⟩ := hmem_of (l - 1) (by omega)
    have hx1 : 1 ≤ x := by
      have := z0.property.1
      omega
    have hbound : (x - 1) + (l - 1) * d < M := by
      have := z1.property.2
      omega
    refine ⟨x - 1, d, hd_pos, hbound, fun i hi => ?_⟩
    obtain ⟨z, hzs, hz⟩ := hmem_of i hi
    exact ⟨z, hzs, by omega⟩
  rcases hcol with ⟨s, hs, h0⟩ | ⟨s, hs, h1⟩
  · obtain ⟨a, d, hd, hbound, hpts⟩ := extractAP (by omega : 2 ≤ 3) hs
    refine no_ap_of_apClear (by omega) hred hd hbound fun i hi => ?_
    obtain ⟨z, hzs, hz⟩ := hpts i hi
    have hcz := h0 z hzs
    dsimp [coloring] at hcz
    have hzsub : z.val - 1 = a + i * d := by omega
    rw [hzsub] at hcz
    by_contra hnt
    simp [hnt] at hcz
  · obtain ⟨a, d, hd, hbound, hpts⟩ := extractAP hk hs
    refine no_ap_of_apClear hk hblue hd hbound fun i hi => ?_
    obtain ⟨z, hzs, hz⟩ := hpts i hi
    have hcz := h1 z hzs
    dsimp [coloring] at hcz
    have hzsub : z.val - 1 = a + i * d := by omega
    rw [hzsub] at hcz
    have hred_false : redMask.testBit (a + i * d) = false := by
      by_contra htr
      have ht : redMask.testBit (a + i * d) = true := by
        cases h : redMask.testBit (a + i * d) <;> simp_all
      simp [ht] at hcz
    have hilt : a + i * d < M := by
      have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hones : (2 ^ M - 1).testBit (a + i * d) = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hilt
    simp [Nat.testBit_xor, hones, hred_false]

lemma guaranteeSet_mono {k r M₁ M₂ : Nat} (hle : M₁ ≤ M₂)
    (h : M₁ ∈ Green14.mixedMonoAPGuaranteeSet k r) :
    M₂ ∈ Green14.mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let res : Icc 1 M₁ → Fin 2 := fun x => coloring ⟨x.val, ⟨x.property.1, le_trans x.property.2 hle⟩⟩
  have lift (l : Nat) (b : Fin 2)
      (hex : ∃ s : Finset (Icc 1 M₁), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, res x = b) :
      ∃ s : Finset (Icc 1 M₂), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength l ∧ ∀ x ∈ s, coloring x = b := by
    rcases hex with ⟨s, hs, hcol⟩
    let emb : Icc 1 M₁ → Icc 1 M₂ := fun x => ⟨x.val, ⟨x.property.1, le_trans x.property.2 hle⟩⟩
    refine ⟨s.image emb, ?_, ?_⟩
    · convert hs using 1
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_image, emb]
      constructor
      · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
        exact ⟨x, hxs, rfl⟩
      · rintro ⟨x, hxs, rfl⟩
        exact ⟨⟨x.val, ⟨x.property.1, le_trans x.property.2 hle⟩⟩, ⟨x, hxs, rfl⟩, rfl⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxs, rfl⟩
      exact hcol x hxs
  rcases h res with h0 | h1
  · exact Or.inl (lift k 0 h0)
  · exact Or.inr (lift r 1 h1)

/-- Combine an upper-bound membership `M + 1 ∈ guaranteeSet` with a bitmask witness on `M`
to conclude exact equality `Green14.W 3 k = M + 1` (ZERO Hales–Jewett needed!). -/
theorem W_eq_of_upper_and_bitmask {M k : Nat} (hk : 2 ≤ k)
    (hupper : M + 1 ∈ Green14.mixedMonoAPGuaranteeSet 3 k)
    (redMask : Nat)
    (hred : apClear M 3 redMask = true)
    (hblue : apClear M k ((2 ^ M - 1) ^^^ redMask) = true) :
    Green14.W 3 k = M + 1 := by
  apply le_antisymm
  · exact Nat.sInf_le hupper
  · apply le_csInf ⟨M + 1, hupper⟩
    intro N hN
    by_contra hlt
    have hle : N ≤ M := by omega
    exact not_mem_guaranteeSet_of_bitmask hk redMask hred hblue (guaranteeSet_mono hle hN)

end SA3Farkas
