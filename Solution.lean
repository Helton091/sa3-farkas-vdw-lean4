module

public import SA3FarkasCert
public import SA3FarkasW37

public section

/-!
# Proved Solution (`0 sorry`, `decide +kernel`, Standard Axioms Only)

Exports the pure-kernel Level-3 Sherali–Adams (`SA3`) mirror-Farkas Positivstellensatz proofs of
`Green14.W 3 3 = 9`, `Green14.W 3 4 = 18`, `Green14.W 3 5 = 22`, `Green14.W 3 6 = 32`, and
`Green14.W 3 7 = 46`, matching the exact definitions and statements in `Challenge.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem Green14.W_3_3_eq_9 : Green14.W 3 3 = 9 := SA3FarkasCert.W_3_3_eq_9
theorem Green14.W_3_4_eq_18 : Green14.W 3 4 = 18 := SA3FarkasCert.W_3_4_eq_18
theorem Green14.W_3_5_eq_22 : Green14.W 3 5 = 22 := SA3FarkasCert.W_3_5_eq_22
theorem Green14.W_3_6_eq_32 : Green14.W 3 6 = 32 := SA3FarkasCert.W_3_6_eq_32
theorem Green14.W_3_7_eq_46 : Green14.W 3 7 = 46 := SA3FarkasW37.W_3_7_eq_46
