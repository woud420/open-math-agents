import A211384Track21RatioPair

/-!
# An odd jump with at most two distinct prime factors must be far out
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem odd_jump_pair (he : ¬Decrease N) (hu : d<N) (hd : 2<d)
    (ho : ¬2∣d) (hj : 2*a (d-1)<a d)
    (hc : d.primeFactors.card≤2) :
    ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ 3≤p ∧ p<q ∧ 1<z ∧ d=p*q*z ∧
      5000000<q*z ∧ factorG p q z=1 ∧
      mult p (q*z)=mult p z ∧ mult q (p*z)=mult q z := by
  obtain ⟨hl,hm,hn,hs⟩ := odd_jump_price he hu hd ho hj
  obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have h₀ : ∃ s : ℕ, s.Prime ∧ s∣d ∧ s≠r := by
    by_contra! hh
    exact hn r _ hr (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (hh _))
  obtain ⟨s,hs₀,hs₁,hs₂⟩ := h₀
  have h₁ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣d ∧ q∣d ∧ p<q := by
    rcases lt_or_gt_of_ne hs₂ with h|h
    · exact ⟨s,r,hs₀,hr,hs₁,hr',h⟩
    exact ⟨r,s,hr,hs₀,hr',hs₁,h⟩
  obtain ⟨p,q,hp,hq,hp',hq',h₂⟩ := h₁
  have hv : ¬2∣p := fun hh => ho (hh.trans hp')
  have h₃ : p.Coprime q := (Nat.coprime_primes hp hq).mpr h₂.ne
  obtain ⟨z,hz⟩ := h₃.mul_dvd_of_dvd_of_dvd hp' hq'
  have hz' : 1<z := by
    have := Nat.pos_of_mul_pos_left (by omega : 0<p*q*z)
    by_contra! hh
    exact hs p q hp hq (by simpa [show z=1 by omega] using hz)
  have hf : ∀ s∈d.primeFactors, s=p ∨ s=q := by
    have h₄ : ({p,q} : Finset ℕ) ⊆ d.primeFactors := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩,
        Nat.mem_primeFactors.mpr ⟨hq,hq',by omega⟩⟩
    have h₅ := Finset.eq_of_subset_of_card_le h₄ (by simpa [h₂.ne] using hc)
    rw [←h₅]
    simp
  subst d
  have h₆ := reset_pair_far he hu hp hq hz' (.inl hv) hm hf h₂.le hl
  exact ⟨p,q,z,hp,hq,by have := hp.two_le;omega,h₂,hz',rfl,h₆,
    (reset_pair_flat he hu hp hq hz' (.inl hv) hm hf).2⟩

theorem odd_jump_three (he : ¬Decrease N) (hu : d<N) (hd : 2<d)
    (ho : ¬2∣d) (hj : 2*a (d-1)<a d)
    (hl : d≤15000000) : 3≤d.primeFactors.card := by
  by_contra! hh
  obtain ⟨p,q,z,_,_,hp,_,_,h,hq,_⟩ := odd_jump_pair he hu hd ho hj (by omega)
  have h₁ := Nat.mul_le_mul_right (q*z) hp
  rw [mul_assoc] at h
  omega

end A211384Track20
#print axioms A211384Track20.odd_jump_pair
#print axioms A211384Track20.odd_jump_three
