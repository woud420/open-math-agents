import A211384DilationGridHigh
import A211384TriCost

/-!
# Absolute cofactor bounds at every scale
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m n d H h b j : ℕ}

theorem global_47 (hm : 200 ≤ m) (hb : 47*m ≤ 8*n) :
    21*a m < a n :=
  global_stable grid_five (by decide) (by decide) hm (by decide) (by omega)

theorem global_31 (hm : 200 ≤ m) (hb : 611*m ≤ 20*n) :
    450*a m < a n :=
  global_stable grid_26 (by decide) (by decide) hm (by decide) (by omega)

theorem global_ten (hm : 200 ≤ m) :
    36*a m < a (10*m) :=
  global_stable grid_8 (by decide) (by decide) hm (by decide) (by omega)

theorem global_fourteen (hm : 200 ≤ m) :
    44*a m < a (14*m) :=
  global_stable grid_11 (by decide) (by decide) hm (by decide) (by omega)

theorem global_17 (hm : 200 ≤ m) :
    78*a m < a (17*m) :=
  global_stable grid_14 (by decide) (by decide) hm (by decide) (by omega)

theorem global_stretch (hm : 200 ≤ m) (hj : 31^j*m ≤ n) :
    451^j*a m ≤ a n := by
  induction j generalizing n with
  | zero =>
    simpa using increasing.monotone hj
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj
    rw [pow_succ',mul_assoc]
    have h₁ := ih (n:=31^j*m) le_rfl
    have h₂ := global_31 (m:=31^j*m) (n:=31*(31^j*m))
      (hm.trans (Nat.le_mul_of_pos_left _ (by positivity))) (by omega)
    rw [mult_eq 31] at h₂
    have h₃ := Nat.mul_le_mul_right (a (31^j*m)) (Nat.lt_of_mul_lt_mul_right h₂)
    rw [←mult_eq] at h₃
    exact (Nat.mul_le_mul_left 451 h₁).trans (h₃.trans (increasing.monotone hj))

end A211384Global
#print axioms A211384Global.global_47
#print axioms A211384Global.global_31
#print axioms A211384Global.global_ten
#print axioms A211384Global.global_fourteen
#print axioms A211384Global.global_17
#print axioms A211384Global.global_stretch
