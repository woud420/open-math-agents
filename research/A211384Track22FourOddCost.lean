import A211384Track22FourOddCount

/-!
# Comparing the modulus with three compressed quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option exponentiation.threshold 1024

theorem FoCenters.cost (hc : FoCenters n b (p*(q*r)) (p*(q*s)) (p*(r*s)) t)
    (h : Prior n) (hd : HighAt t d) (hq : 1<q) (hr : q<r) (hs : r<s)
    (hv : p*(r*s)≤t) (hp : 2^(304*k+28)≤p) (hu : p≤2^(304*k+332)) (hb : 0<b) :
    ∃ x y z, 1<x ∧ x≤t ∧ 1<y ∧ y≤t ∧ 1<z ∧ z≤t ∧
      Q p (r*s)*(Q p (q*s)*Q p (q*r))≤
        Q foWidth x*(Q foWidth y*Q foWidth z)*(b^4*Q 2 d)^(303*k) := by
  obtain ⟨h₁,h₂⟩ := hc.order
  have hi := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have hj := Nat.le_mul_of_pos_right q (by omega : 0<s)
  have hk := Nat.le_mul_of_pos_right r (by omega : 0<s)
  have ht := hd.large
  have he := Nat.mul_pos (Nat.pow_pos hb (n:=4))
    (q_pos (by decide : 0<2) (by omega : 0<d))
  obtain ⟨x,hx,hx',ha⟩ := fo_endpoint (by omega : 1<r*s) (by decide : 1<5) (by decide)
    (by decide : 2^304≤5^131) hp hu hv he (by
      intro i h₃ h₄
      obtain ⟨w,hw,h₅,h₆⟩ := hc.five h h₃ h₄
      exact Nat.le_trans h₆ (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide))
        (hd.best w hw h₅)))
  obtain ⟨y,hy,hy',hc'⟩ := fo_endpoint (by omega : 1<q*s) (by decide : 1<9) (by decide)
    (by decide : 2^304≤9^96) hp hu (by omega : p*(q*s)≤t) he (by
      intro i h₃ h₄
      obtain ⟨w,hw,h₅,h₆⟩ := hc.nine h h₃ h₄
      exact Nat.le_trans h₆ (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide))
        (hd.best w hw h₅)))
  obtain ⟨z,hz,hz',hf⟩ := fo_endpoint (by omega : 1<q*r) (by decide : 1<16) (by decide)
    (by decide : 2^304≤16^76) hp hu (by omega : p*(q*r)≤t) he (by
      intro i h₃ h₄
      obtain ⟨w,hw,h₅,h₆⟩ := hc.sixteen h h₃ h₄
      exact Nat.le_trans h₆ (Nat.mul_le_mul_left _ (hd.best w hw h₅)))
  refine ⟨x,y,z,hx,hx',hy,hy',hz,hz',?_⟩
  have hl := Nat.mul_le_mul ha (Nat.mul_le_mul hc' hf)
  rw [Nat.mul_mul_mul_comm (Q _ y),←Nat.pow_add,Nat.mul_mul_mul_comm (Q _ x),
    ←Nat.pow_add,show 131*k+(96*k+76*k)=303*k by omega] at hl
  exact hl

end A211384Rounding
#print axioms A211384Rounding.FoCenters.cost
