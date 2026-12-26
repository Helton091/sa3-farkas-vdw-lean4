module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Pure Level-3 Sherali–Adams (`SA3`) Mirror-Farkas Proofs of `W(3, 3) = 9`, `W(3, 4) = 18`, `W(3, 5) = 22`, `W(3, 6) = 32`, and `W(3, 7) = 46`

Colour each of `1, ..., N` red (`0`) or blue (`1`). `W(3, r)` (also written `w(2; 3, r)`,
OEIS `A007783`) is the least `N` such that every such 2-colouring contains a red 3-term
arithmetic progression or a blue `r`-term arithmetic progression.

This challenge module specifies five consecutive exact off-diagonal van der Waerden values
proved via pure-kernel Level-3 Sherali–Adams (`SA3`) mirror-Farkas Positivstellensatz
certificates (0 branching for `W(3, 3) = 9` and `W(3, 4) = 18`; 7 nodes for `W(3, 5) = 22`;
14 nodes / 9 leaves for `W(3, 6) = 32` — `1,222×` smaller than `PALOMAR-2026-12-06-000047`;
and 45 nodes / 26 leaves for `W(3, 7) = 46` — `3,566×` smaller than `PALOMAR-2026-12-03-000044`).

All definitions match `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/14.lean`, namespace `Green14`, and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- Exact mixed van der Waerden number `W(3, 3) = 9` (0-branching pure `SA3` Farkas + bitmask). -/
theorem W_3_3_eq_9 : W 3 3 = 9 := by sorry

/-- Exact mixed van der Waerden number `W(3, 4) = 18` (0-branching pure `SA3` Farkas + bitmask). -/
theorem W_3_4_eq_18 : W 3 4 = 18 := by sorry

/-- Exact mixed van der Waerden number `W(3, 5) = 22` (7-node mirror-`SA3` Farkas + bitmask). -/
theorem W_3_5_eq_22 : W 3 5 = 22 := by sorry

/-- Exact mixed van der Waerden number `W(3, 6) = 32` (14-node mirror-`SA3` Farkas + bitmask). -/
theorem W_3_6_eq_32 : W 3 6 = 32 := by sorry

/-- Exact mixed van der Waerden number `W(3, 7) = 46` (45-node mirror-`SA3` Farkas + bitmask). -/
theorem W_3_7_eq_46 : W 3 7 = 46 := by sorry

end Green14
