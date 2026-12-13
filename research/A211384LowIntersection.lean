import A211384LowPrefix

/-!
# A large common factor or large low-prime products in the quotients

Choose any family of divisors Mᵢ of B. The product of all low primes
outside S in B factors as a gcd with every Mᵢ simultaneously, times
the lcm of the products outside S·Mᵢ in the individual quotients.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 500

def omission (B S k M : ℕ) := mass (B/M) (S*M) k

theorem complement {B S k M : ℕ} (hb : 0 < B) (hs : 0 < S) (hd : M ∣ B) :
    mass B S k = (mass B S k).gcd M * omission B S k M := by
  exact split_divisor (Nat.pos_of_dvd_of_pos hd hb)
    (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hb) hs (Nat.div_mul_cancel hd).symm

theorem intersection {B S k : ℕ} (I : Finset ℕ) (m : ℕ → ℕ)
    (hb : 0 < B) (hs : 0 < S) (hd : ∀ i ∈ I, m i ∣ B) :
    mass B S k = (mass B S k).gcd (I.gcd m) *
      I.lcm (fun i => omission B S k (m i)) := by
  let W := mass B S k
  let G := W.gcd (I.gcd m)
  let L := I.lcm (fun i => omission B S k (m i))
  have hdv : G*L ∣ W := by
    have h₀ : G ∣ W := Nat.gcd_dvd_left ..
    apply (Nat.dvd_div_iff_mul_dvd h₀).mp
    apply Finset.lcm_dvd
    intro i hi
    apply (Nat.dvd_div_iff_mul_dvd h₀).mpr
    have h₁ : G ∣ W.gcd (m i) :=
      Nat.dvd_gcd h₀ ((Nat.gcd_dvd_right ..).trans (Finset.gcd_dvd hi))
    exact (Nat.mul_dvd_mul h₁ dvd_rfl).trans
      (dvd_of_eq (complement (k:=k) hb hs (hd i hi)).symm)
  apply Nat.dvd_antisymm _ hdv
  apply mass_dvd
  intro r hr
  have hp := (mem hs hr).1
  have hrw : r ∣ W := dvd_prod_of_mem (fun i => i) hr
  by_cases h : ∀ i ∈ I, r ∣ m i
  · exact dvd_mul_of_dvd_left (Nat.dvd_gcd hrw (Finset.dvd_gcd h)) _
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  have hr' : r ∣ omission B S k (m i) := by
    have h₀ : r ∣ W.gcd (m i)*omission B S k (m i) :=
      hrw.trans (dvd_of_eq (complement hb hs (hd i hi)))
    exact (hp.dvd_mul.mp h₀).resolve_left (fun h' => hne (h'.trans (Nat.gcd_dvd_right ..)))
  exact dvd_mul_of_dvd_right (hr'.trans
    (Finset.dvd_lcm (f:=fun j => omission B S k (m j)) hi)) _

theorem concentration_common {p U k : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) (hu : a (p^2) = a (p^2-1)+1)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100)
    (I : Finset ℕ) (hd : ∀ i ∈ I, i ∣ p^2-1) :
    let B := a (p^2-1)
    let S := a p*a (p-1)
    let W := mass B S k
    a (p^2) < (mass U S k)^300 ∨
      a (p^2) < (W.gcd (I.gcd a))^300 ∨
      a (p^2) < (I.lcm (fun i => omission B S k (a i)))^300 := by
  intro B S W
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hx := positive _ hp.pos
  have hy := positive (p-1) (by omega)
  have hb := positive (p^2-1) (by omega)
  rw [outside_eq (positive _ (by omega)) hb hx hy ha hu,
    intersection I a hb (Nat.mul_pos hx hy) (fun i hi => term_dvd (hd i hi))] at h
  exact independent h

theorem common_or_single {p U k : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) (hu : a (p^2) = a (p^2-1)+1)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100)
    (I : Finset ℕ) (hne : I.Nonempty) (hd : ∀ i ∈ I, i ∣ p^2-1) :
    let B := a (p^2-1)
    let S := a p*a (p-1)
    let W := mass B S k
    a (p^2) < (mass U S k)^300 ∨
      a (p^2) < (W.gcd (I.gcd a))^300 ∨
      ∃ i ∈ I, a (p^2) < (omission B S k (a i))^(300*I.card) := by
  intro B S W
  rcases concentration_common hp hp3 ha hu h I hd with h'|h'|h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  right
  right
  by_contra! hn
  let f := fun i => omission B S k (a i)
  have hp' : 0 < ∏ i ∈ I, f i := prod_pos (fun _ _ => mass_pos ..)
  have h₀ := h'.trans_le (Nat.pow_le_pow_left
    (Nat.le_of_dvd hp' (Finset.lcm_dvd_prod I f)) _)
  have h₁ := Nat.pow_lt_pow_left h₀ (Finset.card_pos.mpr hne).ne'
  rw [← pow_mul,← Finset.prod_pow] at h₁
  exact h₁.not_ge (Finset.prod_le_pow_card I (fun i => f i^(300*I.card)) _ hn)

end A211384LowMass
