import A211384Jump17Narrow

/-!
# Two losses at one index or a small tripling obstruction
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

theorem Failure.isolated (hf : Failure 2 500 (2^8) d) (hd : 2500000<d)
    (hl : d<N) (hs : Solitary 500 p d) : Narrow N := by
  have hp := Nat.prime_of_mem_primeFactors hs.1
  have hp₀ := hp.two_le
  let z := d/p
  have hz : 500≤z := hs.2.1
  have hd' : d=p*z := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hs.1)).symm
  have hs₀ : a d<2^8*M d := hf.step (by decide) (by omega) (by omega)
  have hu : M d≤2^30*a z := by
    apply hs.cost (by omega) (by decide)
    intro i hi
    have h₈ := (increasing.monotone hi.le).trans five_hundred
    rw [pow_succ',mult_eq] at h₈
    exact (Nat.le_mul_of_pos_right _ (pos (p^i) (by positivity))).trans h₈
  have hz' : 1000≤z := by
    by_contra! hh
    have h₁ := (increasing.monotone hh.le).trans thousand
    have h₂ := increasing (show 12000<d by omega)
    have h₃ : 2^80 ≤ a 12000 := by rw [←table_eq _ (by decide) (by decide)];decide +kernel
    omega
  have h₁ := Nat.mul_le_mul_right z hp₀
  by_contra he
  have h₂ : ∀ t, 1000≤t → 2*t<N → 2^23*a t ≤ a (3*t) := by
    intro t ht htt
    have h₁ : 2^23≤ mult 3 t := le_of_not_gt (fun hv => he (narrow_three ht htt hv))
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (mult_eq ..).symm
  have h₃ := h₂ z hz' (by omega)
  by_cases hp' : 9≤p
  · have h₄ := Nat.mul_le_mul_right z hp'
    have h₅ := increasing.monotone (show 3*(3*z)≤d by omega)
    have h₆ := h₂ (3*z) (by omega) (by omega)
    omega
  have h₄ : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by have := hp.eq_two_or_odd;omega
  rcases h₄ with h|h|h|h
  · subst p
    have h₄ : M d≤2^6*a z := hs.cost (by omega) (by decide) (fun _ => cap_binary)
    have h₅ := Nat.mul_le_mul_right (a d) hf.low
    rw [Nat.succ_mul,←mult_eq] at h₅
    have h₆ := increasing (show 3*z<2*d by omega)
    omega
  · have h₄ : M d≤2^10*a z := hs.cost (by omega) (by decide) (fun _ => cap_three_five (.inl h))
    have h₅ := increasing.monotone (show 3*z≤d by rw [hd',h])
    omega
  · have h₄ : M d≤2^10*a z := hs.cost (by omega) (by decide) (fun _ => cap_three_five (.inr h))
    have h₅ := increasing.monotone (show 3*z≤d by rw [hd',h];omega)
    omega
  subst p
  have h₄ : M d≤2^16*a z := hs.cost (by omega) (by decide) (fun _ => cap_seven)
  have h₅ := hf.floor (z:=3*z) (by omega) (by omega)
  have h₆ := increasing (show 2*(3*z)<d by omega)
  omega

theorem narrow_two (hn : 500≤n) (hl : n<N) (hu : mult 2 n<2^8) : Narrow N := by
  obtain ⟨d,hd,hf⟩ := failure (H:=500) (C:=2^8) (k:=2) hn hu
  have hd₀ : 2500000<d := lt_of_not_ge fun hh => hf.low.not_ge (seed_two (d:=d) hf.start hh)
  have hh := hf.not_prime (by decide) (by omega) (by omega) (by decide)
  rcases classify (H:=500) (by omega) (by omega) hh with h|⟨p,h⟩
  · exact .inl ⟨d,hd₀,by omega,hf,h⟩
  exact hf.isolated hd₀ (by omega) h

theorem narrow_drop (hn : 7≤n) (hv : mult 2 n=2) :
    Narrow n ∨ (a n=M n ∧ 128*a (n-1)<a n) := by
  by_cases he : Narrow n
  · exact .inl he
  have hl := low_double hn hv
  have h₀ : 2^8≤ mult 2 (n-1) := le_of_not_gt (fun h => he (narrow_two (by omega) (by omega) h))
  have h₁ := Nat.mul_le_mul_right (a (n-1)) h₀
  have h₂ := increasing (show 2*(n-1)<2*n by omega)
  rw [←mult_eq] at h₁
  rw [mult_eq 2 n,hv] at h₂
  have h₃ := greedy n (by omega)
  rcases (drop_two (by omega) hv (by omega)).2.1 with h|h
  · exact .inr ⟨h,by omega⟩
  omega

end A211384Jump17
#print axioms A211384Jump17.Failure.isolated
#print axioms A211384Jump17.narrow_two
#print axioms A211384Jump17.narrow_drop
