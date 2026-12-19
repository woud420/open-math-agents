import A211384Track22DebtSquare

/-!
# The full multiplier requirement across an exchange of two prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem need_symm (p q z : Nat) : requirement p q z=requirement q p z := by
  rw [requirement,requirement,Nat.mul_comm p q,Nat.mul_comm (a (p*z))]

theorem need_split (hp : 1<p) (hq : 0<q) (hu : 0<u) (hx : 0<x) :
    requirement p q (u*x) ∣ Q u (p*x)*(lossDiv p q x*requirement p u (q*x)) := by
  have hv : 0<p := by omega
  have h₁ := q_pos hv (Nat.mul_pos hu hx)
  have h₂ := q_pos hv hx
  have h₃ := q_pos hv (Nat.mul_pos hq hx)
  have hd : Q p (u*x)∣Q u (p*x)*Q p x := by
    rw [←ratio_swap hx]
    exact Nat.dvd_mul_right ..
  rw [need_eq hp hq (Nat.mul_pos hu hx),need_eq hp hu (Nat.mul_pos hq hx),Nat.mul_left_comm q u]
  exact Nat.dvd_trans (residual_step h₁ h₂ hd)
    (Nat.mul_dvd_mul_left _ (residual_route h₂ h₃))

theorem need_cross {s : Nat} (hp : 1<p) (hq : 0<q) (hr : 1<r) (hs : 0<s) (hw : 0<w) :
    requirement p q (r*(s*w)) ∣ Q r (p*(s*w))*Q s (q*(r*w))*
      (lossDiv p q (s*w)*lossDiv r p (q*w)*requirement r s (p*(q*w))) := by
  have h₁ := need_split hp hq (by omega : 0<r) (Nat.mul_pos hs hw)
  have h₂ := need_split hr (by omega : 0<p) hs (Nat.mul_pos hq hw)
  rw [Nat.mul_left_comm s q w,Nat.mul_left_comm r q w] at h₂
  rw [need_symm p r] at h₁
  exact Nat.dvd_trans (Nat.dvd_trans h₁ (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ h₂)))
    ⟨1,by rw [Nat.mul_one];ac_rfl⟩

theorem need_rule {s : Nat} (hp : 1<p) (hq : 0<q)
    (hr : 1<r) (hs : 0<s) (hw : 0<w)
    (hb : lossDiv p q (s*w)*lossDiv r p (q*w)*requirement r s (p*(q*w))∣b)
    (hh : ∀ c, Nat.Coprime t c → ¬requirement p q (r*(s*w))∣c*b)
    (hu : Nat.Coprime t (Q r (p*(s*w)))) (hv : Nat.Coprime t (Q s (q*(r*w)))) :
    False :=
  hh _ (hu.mul_right hv) (Nat.dvd_trans (need_cross hp hq hr hs hw)
    (Nat.mul_dvd_mul_left _ hb))

end A211384Rounding
#print axioms A211384Rounding.need_symm
#print axioms A211384Rounding.need_split
#print axioms A211384Rounding.need_cross
#print axioms A211384Rounding.need_rule
