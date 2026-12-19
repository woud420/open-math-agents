import A211384Track22SourceReduce

/-!
# Exact cancellation at a shared or distinct pair of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem debt_shrink (hi : 0<i) (hj : 0<j) (he : a z*modulus (p*q*z)=k*m) :
    pairDebt p q z i j=residual (residual (a i*a j) k) m := by
  rw [pairDebt,he,residual_cancel (Nat.mul_pos (positive hi) (positive hj))]

theorem debt_same (hp : 0<p) (hq : 0<q) (hr : 1<r) (hx : 0<x) :
    pairDebt p q (r*x) (p*x) (q*x) =
      residual (lossDiv p q x) (Q r x*K r (p*q*x)) := by
  rw [loss_terms hp hq hx]
  apply debt_shrink (Nat.mul_pos hp hx) (Nat.mul_pos hq hx)
  rw [Nat.mul_mul_mul_comm (a x),Nat.mul_comm (a x),quot,Nat.mul_comm (a (p*q*x)),
    pitch hr (Nat.mul_pos (Nat.mul_pos hp hq) hx),Nat.mul_left_comm r (p*q)]

theorem debt_distinct {s : Nat} (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (hw : 0<w) :
    pairDebt p q (r*(s*w)) (p*(s*w)) (q*(r*w)) =
      residual (requirement (p*s) (q*r) w) (Q (r*s) w) := by
  rw [←Nat.mul_assoc p s,←Nat.mul_assoc q r,requirement]
  apply debt_shrink (Nat.mul_pos (Nat.mul_pos hp hs) hw) (Nat.mul_pos (Nat.mul_pos hq hr) hw)
  rw [Nat.mul_right_comm (a w),Nat.mul_comm (a w),quot,Nat.mul_assoc r s w,
    show p*s*(q*r)*w=p*q*(r*(s*w)) by ac_rfl]

theorem inherited_dvd_need (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    inherited p q z∣requirement p q z := by
  apply (inherited_spec ..).mpr
  have hm (i : Nat) (hi : 0<i) : modulus i∣a i :=
    ⟨multiplier i,by rw [Nat.mul_comm,multiplier_eq hi]⟩
  exact Nat.dvd_trans (Nat.mul_dvd_mul (hm _ (Nat.mul_pos hp hz)) (hm _ (Nat.mul_pos hq hz)))
    ((need_spec hp hq hz).mp (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.debt_shrink
#print axioms A211384Rounding.debt_same
#print axioms A211384Rounding.debt_distinct
#print axioms A211384Rounding.inherited_dvd_need
