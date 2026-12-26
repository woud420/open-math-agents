import A211384Track22RecoverStepCluster

/-!
# Prime power products and denominators with a factor absent from a second product
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {U V P : Finset ℕ} {Y m H : ℕ}

def stepProd (H : ℕ) (U : Finset ℕ) := ∏ p ∈ U, p^H

structure StepPool (P : Finset ℕ) (Y b : ℕ) : Prop where
  base : 12 ≤ Y
  good : ∀ p ∈ P, p.Prime ∧ Y < p ∧ p ≤ b

theorem StepPool.bound (h : StepPool P Y b) (hu : U ⊆ P) (H : ℕ) :
    0 < stepProd H U ∧ stepProd H U ≤ b^(H*#U) := by
  unfold stepProd
  rw [Nat.pow_mul,←prod_const]
  exact ⟨prod_pos fun p hp => Nat.pow_pos (h.good p (hu hp)).1.pos,
    prod_le_prod' fun p hp => Nat.pow_le_pow_left (h.good p (hu hp)).2.2 _⟩

theorem StepPool.smooth (h : StepPool P Y b) (hu : U ⊆ P) (H : ℕ) :
    stepSmooth b (stepProd H U) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [stepProd,prod_empty]
    exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  | @insert p U hp ih =>
    rw [stepProd,prod_insert hp]
    apply stepSmooth.mul _ (ih (fun i hi => hu (mem_insert_of_mem hi)))
    intro q hq hd
    have hh := h.good p (hu (mem_insert_self ..))
    rw [(Nat.prime_dvd_prime_iff_eq hq hh.1).mp (hq.dvd_of_dvd_pow hd)]
    exact hh.2.2

theorem StepPool.coprime (h : StepPool P Y b) (hu : U ⊆ P)
    (hp : p ∈ P) (hi : p ∉ U) (H : ℕ) : p.Coprime (stepProd H U) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i h'
  apply Nat.Coprime.pow_right
  exact (Nat.coprime_primes (h.good _ hp).1 (h.good _ (hu h')).1).mpr
    (by rintro rfl;contradiction)

theorem StepPool.own (h : StepPool P Y b) (hp : p ∈ P)
    (hx : stepSmooth Y x) : p.Coprime x :=
  (h.good _ hp).1.coprime_iff_not_dvd.mpr
    (fun hd => (h.good _ hp).2.1.not_ge (hx p (h.good _ hp).1 hd))

theorem StepPool.space (h : StepPool P Y b) (hu : U ⊆ P) (hv : V ⊆ P)
    (ha : stepSmooth Y x) (hb : stepSmooth Y y)
    (hi : p ∈ P) (hl : p ∉ U) (hj : p ∉ V) (hr : r ≤ 2^H) (hd : p^H ∣ z) :
    Spaced (x*stepProd H U) z (12*(y*stepProd H V)) r := by
  have hc := h.own hi (stepSmooth.small (by decide : 0 < 12) h.base)
  have ht := (h.good _ hi).1.two_le
  apply Spaced.of_dvd (hr.trans (Nat.pow_le_pow_left ht _)) (hd.trans (Nat.dvd_mul_left ..))
  exact (((h.own hi ha).mul_right (h.coprime hu hi hl H)).mul_right
    (hc.mul_right ((h.own hi hb).mul_right (h.coprime hv hi hj H)))).pow_left H

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepPool.bound
#print axioms A211384Rounding.LastFall.StepPool.smooth
#print axioms A211384Rounding.LastFall.StepPool.coprime
#print axioms A211384Rounding.LastFall.StepPool.own
#print axioms A211384Rounding.LastFall.StepPool.space
