import A211384Track22ActualNeighborPrefix

/-!
# A one-crossing test at a proper divisor without a prime-gap condition
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem widest_prefix_descent (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ d) (hd : z=x*d) (hx : 1 < d) (hq : 2*d ≤ q)
    (ha : a (p*(q*x+w-1)) < Q p z*a (q*x)) (hc : Q p z*a (q*x) ≤ a (p*(q*x+w)))
    (hm : (Q p z-1)*accumulated modulus (q*x) w < a (q*x))
    (ht : accumulated modulus (p*(q*x+w-1)) p ≤
      Q p z*accumulated (fee (p*q*z)) (q*x) w) :
    Earlier (p*q*z) := by
  by_contra he
  obtain ⟨k,_,_,h₁,h₂,h₃⟩ := widest_prefix_top h hw ho hd hx hq he
  have hk := locate_upper ha hc h₁ h₂
  rw [show k=w by omega] at h₃
  omega

theorem widest_prefix_overshoot (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ d) (hd : z=x*d) (hx : 1 < d) (hq : 2*d ≤ q)
    (he : ¬ Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧ a (p*(q*x+w-1)) < Q p z*a (q*x) ∧
      Q p z*a (q*x) ≤ a (p*(q*x+w)) ∧
      (a (q*x) ≤ (Q p z-1)*accumulated modulus (q*x) w ∨
       Q p z*(a (q*x)+accumulated (fee (p*q*z)) (q*x) w) ≤ a (p*(q*x+w))) := by
  obtain ⟨w,ha,hb,hc,hh,_⟩ := widest_prefix_top h hw ho hd hx hq he
  refine ⟨w,ha,hb,hc,hh,?_⟩
  have hz := h.base
  have hu := Nat.pos_of_mul_pos_right (by omega : 0 < x*d)
  have hl := h.pair.right.large
  have hp := h.pair.left.large
  have hv := q_pos (by omega : 0 < p) (by omega : 0 < z)
  have ht := prefix_alternative (show 2 ≤ q*x from le_trans hl (Nat.le_mul_of_pos_right _ hu))
    he (b:=Q p z-1) (p:=p) (w:=w) (by rwa [Nat.sub_add_cancel hv])
  rwa [Nat.sub_add_cancel hv] at ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.widest_prefix_descent
#print axioms A211384Rounding.LastFall.widest_prefix_overshoot
