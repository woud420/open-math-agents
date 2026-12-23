import A211384Track22ActualNeighborLevel

/-!
# Both necessary costs at every small divisor of a largest base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem widest_prefix_cost (h : Peak p q z)
    (hd : z=x*d) (hx : 1 < d)
    (hq : 2*d ≤ q) (hl : Q p (q*x) ≤ b) (hb : b < Q p z)
    (he : ¬Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧
      a (p*(q*x+w-1)) < (b+1)*a (q*x) ∧ (b+1)*a (q*x) ≤ a (p*(q*x+w)) ∧
      (a (q*x) ≤ b*accumulated modulus (q*x) w ∨
       (b+1)*accumulated (fee (p*q*z)) (q*x) w <
         accumulated modulus (p*(q*x+w-1)) p) := by
  have hz := h.base
  have hv := Nat.mul_le_mul_right x hq
  rw [Nat.mul_assoc,Nat.mul_comm d x,←hd] at hv
  have hh := Nat.mul_le_mul_left (q*x) (by omega : 2 ≤ d)
  rw [Nat.mul_comm _ 2,Nat.mul_assoc,←hd] at hh
  exact prefix_cost h (by omega) (by omega) hl hb he

theorem widest_prefix_top (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ d) (hd : z=x*d) (hx : 1 < d)
    (hq : 2*d ≤ q) (he : ¬Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧
      a (p*(q*x+w-1)) < Q p z*a (q*x) ∧ Q p z*a (q*x) ≤ a (p*(q*x+w)) ∧
      (a (q*x) ≤ (Q p z-1)*accumulated modulus (q*x) w ∨
       Q p z*accumulated (fee (p*q*z)) (q*x) w <
         accumulated modulus (p*(q*x+w-1)) p) := by
  have hl := short_delete h hw ho (by omega : d < q) hd
  have ht := widest_prefix_cost h hd hx hq (show Q p (q*x) ≤ Q p z-1 by omega) (by omega) he
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Q p z)] at ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.widest_prefix_cost
#print axioms A211384Rounding.LastFall.widest_prefix_top
