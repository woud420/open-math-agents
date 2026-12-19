import A211384Track22InterpExtraLoss

/-!
# A bound for every binary peak passing the one-sided inequality
-/
namespace A211384Rounding

variable {p q z x r s n b c d u v k : Nat}

theorem Prior.interp_extra_single (h : Prior n) (hx : 1<x)
    (hr : 100≤r) (hs : r<s) (ho : ¬2∣r) (ho' : ¬2∣s) (hn : 2*(r*(s*x))<n) :
    a (r*(s*x))^3 ≤ a (r*(s*x)-1)^3*Q 2 (r*(s*x))*H r s x ^ 3 := by
  have hv := h.interp_extra_cube hx hr hs (by omega)
  have hg : 0<G r s x := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega))
  have hh := interp_extra_balance (by omega : 1<r) (by omega : 1<s) hx
  have ha := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (a (r*(s*x))) hg) 3
  rw [hh,Nat.mul_comm (H ..),Nat.mul_pow] at ha
  apply Nat.le_trans ha
  refine Nat.mul_le_mul_right _ (Nat.le_trans hv (Nat.mul_le_mul_left _
    (show Q 2 x≤Q 2 (r*(s*x)) from ?_)))
  rw [←Nat.mul_assoc]
  exact h.row (by decide) (Nat.mul_pos (by omega) (by omega)) hx
    (.inr (fun hd=>ho' ((twoPrime.coprime_of_not_dvd ho).dvd_of_dvd_mul_left hd)))
    (by rwa [Nat.mul_assoc])

theorem Peak.interp_extra_one_sided (h : Peak 2 q (r*(s*x))) (hx : 1<x)
    (hr : 100≤r) (hs : r<s)
    (ha : (test 2 q (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hf : (test 2 q (r*(s*x))).fits (a (r*(s*x)-1)+2))
    (ho : ¬2∣r) (ho' : ¬2∣s)
    (hb : k^3*H r s x ^ 6 ≤ Q 2 (r*(s*x))) :
    k*a (r*(s*x)) ≤ Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  have hu := Nat.le_mul_of_pos_right r (Nat.mul_pos (by omega : 0<s) (by omega : 0<x))
  have hq := h.pair.right.large
  have hn := lt_index hq (by omega : 0<2*(r*(s*x)))
  rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q] at hn
  exact interp_extra_convert hb
    (h.before.interp_extra_single hx hr hs ho ho' hn)
    (h.interp_extra_loss (by omega) ha hf) (positive (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_extra_single
#print axioms A211384Rounding.Peak.interp_extra_one_sided
