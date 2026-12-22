import A211384Track22ActualPair
import A211384Track22ActualPath
import A211384Track22PowerBack

/-!
# A crossing cannot land at a prime-power endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem crossing_step (hp : 0 < p) (hi : 3 ≤ i) (hu : c ≤ Q p (i-1))
    (hv : Q p i < c) : a i + a p ≤ c*(a i - a (i-1)) := by
  have ht := cost hp hi hu (Nat.le_refl _)
  have hl := Nat.mul_le_mul_right (a i) (show Q p i + 1 ≤ c by omega)
  rw [Nat.add_mul,Nat.one_mul] at hl
  rw [Nat.mul_sub]
  omega

theorem crossing_limit (hp : 0 < p) (hi : 3 ≤ i) (hu : c ≤ Q p (i-1))
    (hv : Q p i < c) : a i < c*modulus i := by
  have ha := crossing_step hp hi hu hv
  have hh := step_le hi
  exact (lt_of_lt_of_le (Nat.lt_add_of_pos_right (positive hp)) ha).trans_le
    (Nat.mul_le_mul_left _ (by omega))

theorem ratio_floor (hp : 0 < p) (hi : 3 ≤ i) :
    min (Q p (i-1)) (a i / modulus i) ≤ Q p i := by
  apply Nat.le_of_not_lt
  intro h
  have hl := lt_min_iff.mp h
  have ht := crossing_limit hp hi (by exact hl.1 : Q p i + 1 ≤ Q p (i-1)) (by omega)
  have hu := (Nat.le_div_iff_mul_le (modulus_pos i)).mp
    (show Q p i + 1 ≤ a i / modulus i by omega)
  omega

theorem endpoint (hp : IsPrime p) (hi : 3 ≤ p*p^j) :
    min (Q p (p*p^j-1)) (R p j) ≤ R p (j+1) := by
  have hl := hp.large
  have ht := ratio_floor (by omega : 0 < p) hi
  rw [power_modulus hp] at ht
  rwa [R,R,Nat.pow_succ']

theorem power_cross (hp : IsPrime p) (hz : 1 < p^j)
    (hd : R p (j+1) < R p j) :
    ∃ i, p^j < i ∧ i < p^(j+1) ∧ Exit p (p^(j+1)) (R p j) i ∧
      a i + a p ≤ R p j*(a i - a (i-1)) ∧ a i < R p j*modulus i := by
  have hl := hp.large
  have hn := lt_index hl (show 0 < p^j by omega)
  rw [R,Nat.pow_succ'] at hd
  obtain ⟨i,hi,h⟩ := exists_exit hz hn.le (Nat.le_refl _) hd
  have he : i ≠ p*p^j := by
    intro he
    have hu := h.high
    rw [he] at hu
    have hh := endpoint (j:=j) hp (by omega)
    change R p j ≤ Q p (p*p^j-1) at hu
    rw [min_eq_right hu] at hh
    change R p j ≤ Q p (p^(j+1)) at hh
    rw [Nat.pow_succ'] at hh
    exact hd.not_ge hh
  have hu := h.upto
  have hv := h.low i (Nat.le_refl _) hu
  rw [Nat.pow_succ']
  exact ⟨i,hi,by omega,h,crossing_step (by omega) (by omega) h.high hv,
    crossing_limit (by omega) (by omega) h.high hv⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.crossing_step
#print axioms A211384Rounding.LastFall.crossing_limit
#print axioms A211384Rounding.LastFall.ratio_floor
#print axioms A211384Rounding.LastFall.endpoint
#print axioms A211384Rounding.LastFall.power_cross
