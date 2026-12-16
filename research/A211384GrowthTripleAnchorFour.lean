import A211384GrowthTripleAnchor

/-!
# Choosing composite odd indices with prescribed small prime factors
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

private def cover (i top : ℕ) : List ℕ → Bool
  | [] => decide (top < i)
  | m::ms =>
    A211384GreedyTable.prime m &&
    decide (m≤5000000 ∧ m%4=3 ∧ 101*m<2*i) &&
    cover ((97*m-1)*5/7+1) top ms

private theorem cover_sound {i top : ℕ} {ms : List ℕ}
    (hc : cover i top ms=true) (hl : i ≤ q) (hu : q ≤ top) :
    ∃ m : ℕ, m.Prime ∧ m%4=3 ∧ 7*q≤5*(97*m-1) ∧ 101*m<2*q := by
  induction ms generalizing i with
  | nil => have := of_decide_eq_true (show decide (top < i)=true from hc);omega
  | cons m ms ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,h₀,h₁,h₂⟩,hc⟩ := hc
    by_cases h : 7*q≤5*(97*m-1)
    · exact ⟨m,(A211384GreedyTable.prime_iff h₀).mp hp,h₁,h,by omega⟩
    exact ih hc (by omega)

theorem anchor_four (hq : 200000 ≤ q) :
    ∃ m : ℕ, m.Prime ∧ m%4=3 ∧ 7*q≤5*(97*m-1) ∧ 101*m<2*q := by
  by_cases hu : q≤160000000
  · exact cover_sound
      (ms:=[3947, 5407, 7411, 10163, 13931, 19087, 26183, 35911, 49223, 67531, 92647,
        127103, 174367, 239179, 328127, 450127, 617531, 847247, 1162367, 1594643, 2187827,
        3001643]) (by decide +kernel) hq hu
  let u := 7*q/485+1
  by_cases hm : u≤2^128
  · obtain ⟨v,w,m,_,_,hp,h₀,h₁,h₂,h₃,h₄⟩ := below_power
      (show 2250000≤ u by unfold u;omega) hm
    unfold u at *
    exact ⟨m,hp,by omega,by omega,by omega⟩
  obtain ⟨f,hf⟩ := A211384AP.Four.many_four (show 2^127≤ u by norm_num at hm ⊢;omega)
  obtain ⟨hp,hl,hb,ho⟩ := hf 0
  unfold u at *
  exact ⟨f 0,hp,ho,by omega,by omega⟩

private theorem semiprime_M (hp : p.Prime) (hm : m.Prime) :
    M (p*m) ≤ a p*a m := by
  apply Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hm.pos))
  apply A211384Drop.from_cofactors (Nat.mul_pos hp.pos hm.pos)
  intro t ht
  obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp ht
  rcases ht.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq ht hp).mp h,Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_left ..
  rw [(Nat.prime_dvd_prime_iff_eq ht hm).mp h,Nat.mul_div_cancel _ hm.pos]
  exact dvd_mul_right ..

theorem semiprime_smooth (he : ¬Decrease N) (hp : p.Prime) (hm : m.Prime)
    (hp' : 5≤p) (hv : a p≤512^2) (hm' : 500≤ m) (hl : p*m<N) :
    a (p*m) ≤ 2*a (p*m-1) := by
  have ht := Nat.mul_le_mul_right m hp'
  have h₀ := Nat.mul_le_mul_right (a m) (double_floor (small he) hm' (by omega))
  have h₁ := Nat.mul_le_mul_right (a (2*m)) (double_floor (small he) (show 500≤2*m by omega) (by omega))
  rw [←mult_eq] at h₀ h₁
  have h₂ := increasing.monotone (show 2*(2*m)≤p*m-1 by omega)
  have h₃ := (semiprime_M hp hm).trans (Nat.mul_le_mul_right _ hv)
  have h₄ := greedy (p*m) (by omega)
  omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.anchor_four
#print axioms A211384GrowthTriple.semiprime_smooth
