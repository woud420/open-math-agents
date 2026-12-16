import A211384Jump17Box

/-!
# Isolated first tripling failures require a small dilation prime
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

theorem Failure.not_prime (hf : Failure k H C d) (hk : 0<k)
    (hn : 1000<d) (hd : H<d) (hb : C ≤ 2^23) : ¬d.Prime := by
  intro hp
  have h₁ := OMA.A211384.prime_increment d (by omega) hp
  have h₂ := increasing.monotone (show 500≤d-1 by omega)
  have h₃ := prime_floor
  have h₄ := Nat.mul_le_mul_right (a (d-1)) (hf.prior (d-1) (by omega) (by omega))
  have h₅ := Nat.mul_le_mul_right (a d) hf.low
  rw [←mult_eq] at h₄
  rw [Nat.succ_mul,←mult_eq] at h₅
  have := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) hk)
  nlinarith

theorem Failure.floor (hf : Failure k H C d) (hl : H≤z) (hu : z<d) : C*a z ≤ a (k*z) :=
  (Nat.mul_le_mul_right _ (hf.prior z hl hu)).trans_eq (mult_eq ..).symm

theorem Failure.triple_small (hf : Failure 3 1000 (2^23) d)
    (hd : 1664100<d) (hs : Solitary 1000 p d) : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
  have hp := Nat.prime_of_mem_primeFactors hs.1
  suffices p<9 by have := hp.eq_two_or_odd;have := hp.two_le;omega
  by_contra! h
  let z := d/p
  have hz : 1000≤z := hs.2.1
  have hd' : d=p*z := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hs.1)).symm
  have hs₀ : a d<2^23*M d := hf.step (by decide) (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_right z h
  have h₂ := hf.floor hz (by omega)
  have h₃ := hf.floor (z:=3*z) (by omega) (by omega)
  by_cases h' : p<27
  · have h₄ : M d≤2^23*a z :=
      hs.cost (by omega) (by decide) (fun _ => cap_mid hp h h')
    have h₅ := increasing.monotone (show 3*(3*z)≤d by omega)
    omega
  have h₄ := Nat.mul_le_mul_right z (show 27≤p by omega)
  have h₅ := hf.floor (z:=3*(3*z)) (by omega) (by omega)
  have h₆ := increasing.monotone (show 3*(3*(3*z))≤d by omega)
  have h₇ : M d≤2^40*a z := by
    apply hs.cost (by omega) (by decide)
    intro i hi
    have h₈ := (increasing.monotone hi.le).trans thousand
    rw [pow_succ',mult_eq] at h₈
    have hp₀ := hp.pos
    exact (Nat.le_mul_of_pos_right _ (pos (p^i) (by positivity))).trans h₈
  omega

def Narrow (N : ℕ) : Prop :=
  (∃ d, 2500000<d ∧ d<N ∧ Failure 2 500 (2^8) d ∧ Simultaneous 500 d) ∨
  (∃ d, 1664100<d ∧ 2*d<N ∧ Failure 3 1000 (2^23) d ∧
    (Simultaneous 1000 d ∨ ∃ p, (p=2 ∨ p=3 ∨ p=5 ∨ p=7) ∧
      Solitary 1000 p d ∧ DeletionCase 1000 p d))

theorem narrow_three (hn : 1000≤n) (hl : 2*n<N) (hu : mult 3 n<2^23) : Narrow N := by
  obtain ⟨d,hd,hf⟩ := failure (H:=1000) (C:=2^23) (k:=3) hn hu
  have hd₀ : 1664100<d := lt_of_not_ge fun hh => hf.low.not_ge (seed_three (d:=d) hf.start hh)
  refine .inr ⟨d,hd₀,by omega,hf,?_⟩
  have hh := hf.not_prime (by decide) (by omega) (by omega) (by decide)
  rcases classify (H:=1000) (by omega) (by omega) hh with h|⟨p,h⟩
  · exact .inl h
  exact .inr ⟨p,hf.triple_small hd₀ h,h,h.shape (by omega)⟩

end A211384Jump17
#print axioms A211384Jump17.Failure.triple_small
#print axioms A211384Jump17.narrow_three
