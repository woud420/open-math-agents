import A211384Track22ActualWindowCap
import A211384Track22FinitePowerProductChain

/-!
# Interleaving the two rows at a prime and its predecessor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem rows_end (hp : p.Prime) (hl : 3 ≤ p) (he : a (p^2) = a p^2) :
    Q (p-1) p = a (p-1) ∧ Q (p+1) (p-1) = a p+1 := by
  obtain ⟨h₁,h₂⟩ := square_endpoints hp hl he
  constructor
  · apply Nat.eq_of_mul_eq_mul_right (positive hp.pos)
    rw [quot,h₁]
  apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < p-1))
  rw [quot,Nat.mul_comm (p+1),h₂,Nat.mul_comm]

theorem row_mesh (hp : p.Prime) (hl : 3 ≤ p) (he : a (p^2) = a p^2)
    (hi : 0 < i) (ht : i < p) :
    Q i (p-1) ≤ Q i p ∧ Q i p ≤ a (p-1) ∧ (i+1 < p → Q i p < Q (i+1) (p-1)) := by
  have hh : Q i p ≤ a (p-1) := by
    rcases (show i = p-1 ∨ i < p-1 by omega) with h|h
    · rw [h,(rows_end hp hl he).1]
    exact ((quotient_strict hp.pos h).trans_eq (rows_end hp hl he).1).le
  have hz := strict_index (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hi)
  have hx := prime_step (prime_iff.mpr hp) hl
  rw [←quot,←quot i p,hx,Nat.mul_add,Nat.mul_one] at hz
  refine ⟨?_,hh,?_⟩
  · by_contra! hd
    have hm := Nat.mul_le_mul_right (a (p-1)) (show Q i p+1 ≤ Q i (p-1) by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  intro ht'
  have hv : i*p < (i+1)*(p-1) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right i hp.pos
    omega
  have h₁ := strict_index hv
  rw [←quot,←quot (i+1) (p-1),hx,Nat.mul_add,Nat.mul_one] at h₁
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_right_lt h₁)

theorem row_separation (hp : p.Prime) (hl : 3 ≤ p) (he : a (p^2) = a p^2)
    (hi : i ∣ p-1) (hj : j ∣ p+1) :
    Nat.gcd (Q i p) (Q j (p-1)) ∣ 2 := by
  have h₁ := (quotient_dvd hp.pos hi).trans (dvd_of_eq (rows_end hp hl he).1)
  have h₂ := (quotient_dvd (by omega : 0 < p-1) hj).trans (dvd_of_eq (rows_end hp hl he).2)
  have h₃ := Nat.dvd_sub ((Nat.gcd_dvd_right _ _).trans h₂) ((Nat.gcd_dvd_left _ _).trans h₁)
  rw [prime_step (prime_iff.mpr hp) hl,show a (p-1)+1+1-a (p-1)=2 by omega] at h₃
  exact h₃

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.rows_end
#print axioms A211384Rounding.LastFall.row_mesh
#print axioms A211384Rounding.LastFall.row_separation
