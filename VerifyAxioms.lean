module

public import SA3FarkasEngine
public import SA3FarkasCert
public import SA3FarkasW37
public import Solution

/-!
# Cross-Module Import Smoke Test & `#print axioms` Audit

Verifies that all 27 public theorems in `SA3FarkasEngine`, `SA3FarkasCert`, and `SA3FarkasW37`
plus the 5 Palomar `Solution` exports (`Green14.W_3_3_eq_9` through `Green14.W_3_7_eq_46`) are
cleanly importable under Lean 4.36.0 `module` visibility and depend ONLY on the standard
Lean/Mathlib axiom subset `[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/

#print axioms SA3Farkas.sa3_farkas_unsat
#print axioms SA3Farkas.sa3_tree_unsat
#print axioms SA3Farkas.good_of_sa3_cert
#print axioms SA3Farkas.good_of_sa3_tree
#print axioms SA3Farkas.mem_guaranteeSet_of_good
#print axioms SA3Farkas.W_le_of_sa3_cert
#print axioms SA3Farkas.W_le_of_sa3_tree
#print axioms SA3Farkas.W_eq_of_upper_and_bitmask

#print axioms SA3FarkasCert.cert_W3_3_9_ok
#print axioms SA3FarkasCert.good_W3_3_9
#print axioms SA3FarkasCert.W_3_3_le_9
#print axioms SA3FarkasCert.W_3_3_eq_9

#print axioms SA3FarkasCert.cert_W3_4_18_ok
#print axioms SA3FarkasCert.good_W3_4_18
#print axioms SA3FarkasCert.W_3_4_le_18
#print axioms SA3FarkasCert.W_3_4_eq_18

#print axioms SA3FarkasCert.tree_W3_5_22_ok
#print axioms SA3FarkasCert.good_W3_5_22
#print axioms SA3FarkasCert.W_3_5_le_22
#print axioms SA3FarkasCert.W_3_5_eq_22

#print axioms SA3FarkasCert.tree_W3_6_32_ok
#print axioms SA3FarkasCert.good_W3_6_32
#print axioms SA3FarkasCert.W_3_6_le_32
#print axioms SA3FarkasCert.W_3_6_eq_32

#print axioms SA3FarkasW37.good_W3_7_46
#print axioms SA3FarkasW37.W_3_7_le_46
#print axioms SA3FarkasW37.W_3_7_eq_46

#print axioms Green14.W_3_3_eq_9
#print axioms Green14.W_3_4_eq_18
#print axioms Green14.W_3_5_eq_22
#print axioms Green14.W_3_6_eq_32
#print axioms Green14.W_3_7_eq_46
