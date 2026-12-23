import A211384Track22ActualNeighborScale

/-!
# Using the actual overshoot instead of the sum of upper moduli
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem last_modulus_floor (hp : 1 < p) (hi : 1 < i) :
    a i ≤ accumulated modulus (p*(i-1)) p := by
  have hk := pitch_pos hp (by omega : 0 < i)
  have hh := Nat.le_mul_of_pos_left (a i) hk
  rw [pitch hp (by omega : 0 < i)] at hh
  unfold accumulated
  have he := sum_le_sum_of_subset_of_nonneg
    (f:=fun k => modulus (p*(i-1)+k+1))
    (show ({p-1} : Finset ℕ) ⊆ range p by simp;omega) (by intros;omega)
  rw [sum_singleton,show p*(i-1)+(p-1)+1=p*i by
    rw [Nat.mul_sub,Nat.mul_one]; have := Nat.le_mul_of_pos_right p (by omega : 0 < i);omega] at he
  exact hh.trans he

theorem prefix_actual_descent (hx : 2 ≤ x)
    (hc : (b+1)*a x ≤ a (p*(x+w)))
    (hm : b*accumulated modulus x w < a x)
    (ht : a (p*(x+w))-(b+1)*a x < (b+1)*accumulated (fee n) x w) :
    Earlier n := by
  by_contra he
  have hh := (prefix_alternative hx he hc).resolve_left hm.not_ge
  rw [Nat.mul_add] at hh
  omega

theorem widest_actual_descent (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ d) (hd : z=x*d) (hx : 1 < d) (hq : 2*d ≤ q)
    (ha : a (p*(q*x+w-1)) < Q p z*a (q*x)) (hc : Q p z*a (q*x) ≤ a (p*(q*x+w)))
    (hm : (Q p z-1)*accumulated modulus (q*x) w < a (q*x))
    (ht : a (p*(q*x+w))-Q p z*a (q*x) < Q p z*accumulated (fee (p*q*z)) (q*x) w) :
    Earlier (p*q*z) := by
  by_contra he
  obtain ⟨k,_,_,h₁,h₂,h₃⟩ := widest_prefix_overshoot h hw ho hd hx hq he
  have hk := locate_upper ha hc h₁ h₂
  rw [show k=w by omega,Nat.mul_add] at h₃
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.last_modulus_floor
#print axioms A211384Rounding.LastFall.prefix_actual_descent
#print axioms A211384Rounding.LastFall.widest_actual_descent
