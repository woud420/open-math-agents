import A211384Track21RatioPower

/-!
# No size cutoff in the obstruction at the successor of a repeated prime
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


theorem odd_square_next (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hj : 2*a (p*q*p-1)<a (p*q*p)) :
    2*((p-1)*a p)<p*a (p+1) := by
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hp.two_le
  have hm := (A211384Prong.low_multiplier (by omega : 3≤p*q*p)
    (by omega)).resolve_right (by have := greedy _ (by omega : 3≤p*q*p);omega)
  have hs : ∀ s∈(p*q*p).primeFactors, s=p ∨ s=q := by
    intro s hs
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hs
    rcases hr.dvd_mul.mp hd with hw|hw
    · exact (hr.dvd_mul.mp hw).imp (Nat.prime_dvd_prime_iff_eq hr hp).mp
        (Nat.prime_dvd_prime_iff_eq hr hq).mp
    exact .inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp hw)
  have hf := (reset_pair_flat he ht hp hq hp.one_lt (.inl ho) hm hs).2.2.2
  have hd : p+1∣p*p-1 := by
    refine ⟨p-1,?_⟩
    rw [add_mul,one_mul,Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_left p hp.pos
    have := hp.pos
    omega
  exact flat_power_growth he ht hp hq hp.one_lt ho' hf hj (by omega) hd (pow_one p).symm

theorem odd_square_lower (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hj : 2*a (p*q*p-1)<a (p*q*p)) : 7≤p := by
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hp.two_le
  have hh : ¬2∣p*q*p := fun hh => (Nat.prime_two.dvd_mul.mp hh).elim
    (fun hw => (Nat.prime_two.dvd_mul.mp hw).elim ho ho') ho
  obtain ⟨hl,hm,_⟩ := odd_jump_price he ht (by omega) hh hj
  have hs : ∀ s∈(p*q*p).primeFactors, s=p ∨ s=q := by
    intro s hs
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hs
    rcases hr.dvd_mul.mp hd with hw|hw
    · exact (hr.dvd_mul.mp hw).imp (Nat.prime_dvd_prime_iff_eq hr hp).mp
        (Nat.prime_dvd_prime_iff_eq hr hq).mp
    exact .inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp hw)
  have hf := (reset_pair_flat he ht hp hq hp.one_lt (.inl ho) hm hs).2.2.1
  by_contra! hw
  have hl' : 500≤q*p := by
    rw [mul_assoc] at hl
    by_contra! h
    have := Nat.mul_le_mul (show p≤6 by omega) (show q*p≤500 by omega)
    omega
  have hp' := hp.two_le
  have h₁ := Nat.mul_le_mul_right (q*p) hp'
  have h₂ := A211384GrowthTriple.double_floor (A211384GrowthTriple.small he) hl'
    (h₁.trans_lt (by rwa [←mul_assoc]))
  have h₃ := (mult_increasing (Nat.mul_pos hq.pos hp.pos)).monotone hp'
  rw [hf] at h₃
  have h₄ : mult p p<512 := by
    have : p=3 ∨ p=5 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  omega

theorem odd_square_jump (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hj : 2*a (p*q*p-1)<a (p*q*p)) :
    3*a p<2*a (p+1) ∧ (a (p+1)=M (p+1) ∨ a (p+1)=2*M (p+1)) ∧
    (∀ r k : ℕ, r.Prime → p+1≠r^k) ∧
    (∀ r s : ℕ, r.Prime → s.Prime → p+1=r*s → s<500) := by
  have h₁ := odd_square_next he ht hp hq ho ho' hj
  have hp₀ := hp.two_le
  have hl := odd_square_lower he ht hp hq ho ho' hj
  have hg : 3*a p<2*a (p+1) := by
    have h₂ := Nat.mul_le_mul_right (a p) (show 3*p≤4*(p-1) by omega)
    have h₃ : 3*p*a p<2*(p*a (p+1)) := h₂.trans_lt (by
      rw [mul_assoc 4,show 4=2*2 by decide,mul_assoc 2 2]
      exact Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<2))
    rw [mul_assoc,mul_left_comm 3,mul_left_comm 2 p] at h₃
    exact Nat.lt_of_mul_lt_mul_left h₃
  have hp' : 8≤p+1 := by omega
  refine ⟨hg,A211384Prong.low_multiplier (by omega)
    (by rwa [Nat.add_sub_cancel]), A211384Prong.no_power hp'
    (by rwa [Nat.add_sub_cancel]),?_⟩
  intro r s hr hs h
  have hu : p+1<N := by
    have := (Nat.mul_le_mul_left p hq.two_le).trans (Nat.le_mul_of_pos_right (p*q) hp.pos)
    omega
  by_contra! hh
  have h₄ := A211384GrowthTriple.smooth he hr hs hh (h.symm.trans_lt hu)
  rw [←h,Nat.add_sub_cancel] at h₄
  omega

end A211384Track20
#print axioms A211384Track20.odd_square_next
#print axioms A211384Track20.odd_square_lower
#print axioms A211384Track20.odd_square_jump
