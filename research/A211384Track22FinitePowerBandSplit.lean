import A211384Track22FinitePowerBandPeak
import A211384Track22OrbitBowScaleFactor

/-!
# Endpoint equations for every unit step at an odd prime square

The two independent multipliers c and H coincide only in the
narrow case. The comparison here allows them to be arbitrarily far apart.
-/

namespace A211384Rounding.PowerLoss

variable {p m j c H : ℕ}

structure SquarePair (p c H : ℕ) : Prop where
  prime : p.Prime
  large : 3 ≤ p
  left_pos : 0 < c
  le : c ≤ H
  left : a ((p-1)*p) = a (p-1)*(a p*c)
  right : a ((p-1)*(p+1)) = a (p-1)*(a p*H+1)

theorem square_pair (hp : p.Prime) (hl : 3 ≤ p)
    (hs : a (p^2) = a (p^2-1)+1) :
    ∃ c H, SquarePair p c H ∧ a (p^2) = a p*(a (p-1)*H+1) := by
  have he : p^2-1 = (p-1)*(p+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul,sq]
    have := Nat.le_mul_of_pos_right p hp.pos
    omega
  obtain ⟨H,_,hH,hr,_⟩ := orbit_bow_scale_factor (prime_iff.mpr hp) hl
    (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) ⟨p+1,he⟩ (by nlinarith) hs
  rw [he] at hr
  have hx := prime_step (prime_iff.mpr hp) hl
  have hc : (a (p-1)).Coprime (a p) := by
    rw [hx,Nat.coprime_self_add_right];exact Nat.coprime_one_right _
  obtain ⟨c,hc⟩ := hc.mul_dvd_of_dvd_of_dvd (divides (Nat.dvd_mul_right (p-1) p))
    (divides (Nat.dvd_mul_left p (p-1)))
  have hg := positive (Nat.mul_pos (by omega : 0 < p-1) hp.pos)
  have hc₀ := Nat.pos_of_mul_pos_left (hc ▸ hg : 0 < a (p-1)*a p*c)
  rw [Nat.mul_assoc] at hc
  have h := strict_index (Nat.mul_lt_mul_of_pos_left (by omega : p < p+1)
    (by omega : 0 < p-1))
  rw [hc,hr] at h
  have hb := Nat.lt_of_mul_lt_mul_left h
  have hv : c ≤ H := Nat.le_of_mul_le_mul_left (by omega : a p*c ≤ a p*H)
    (positive hp.pos)
  exact ⟨c,H,⟨hp,hl,hc₀,hv,hc,hr⟩,hH⟩

def sectionRise (p j : ℕ) := a (j*(p+1))-a (j*p)

theorem SquarePair.balance (b : SquarePair p c H) (he : m*j = p-1) :
    Balance (a p) (a (p-1)) H c (Q m (j*p)) (Q m (j*(p+1)))
      (Q j p) (sectionRise p j) := by
  have hp := b.large
  have hj := Nat.pos_of_mul_pos_left (by omega : 0 < m*j)
  have hs := strict_index (Nat.mul_lt_mul_of_pos_left (by omega : p < p+1) hj)
  refine ⟨prime_step (prime_iff.mpr b.prime) hp,positive (by omega),b.left_pos,
    b.le,Nat.sub_pos_of_lt hs,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (positive b.prime.pos)
    rw [Nat.mul_assoc,quot,quot,← Nat.mul_assoc m,he,b.left]
    ring
  · rw [quot,sectionRise,Nat.add_sub_of_le hs.le,quot,← Nat.mul_assoc,he,b.right]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.square_pair
#print axioms A211384Rounding.PowerLoss.SquarePair.balance
