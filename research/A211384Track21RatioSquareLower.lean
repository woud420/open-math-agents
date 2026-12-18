import A211384Track21RatioSquare
import A211384Track21QuadFloor
import A211384Track21TripleCap

/-!
# An absolute lower bound for the repeated prime in a large odd jump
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


set_option exponentiation.threshold 5000

theorem power_cap_small : a 4096≤2^1100 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem far_sixty_four (he : ¬Decrease N) (hn : 64*n<N) (hl : 2500000≤n) :
    2^3300< mult 64 n := by
  have h₀ := far_q4 he (by omega : 4*n<N) hl
  have h₁ := far_q4 he (by omega : 4*(4*n)<N) (by omega)
  have h₂ := far_q4 he (by omega : 4*(4*(4*n))<N) (by omega)
  have h₃ := Nat.mul_lt_mul_of_pos_right h₀ (pos _ (show 0<n by omega))
  have h₄ := Nat.mul_lt_mul_of_pos_right h₁ (pos _ (show 0<4*n by omega))
  have h₅ := Nat.mul_lt_mul_of_pos_right h₂ (pos _ (show 0<4*(4*n) by omega))
  rw [←mult_eq] at h₃ h₄ h₅
  have h₆ := (Nat.mul_le_mul_left (2^1100) h₃.le).trans_lt h₄
  have h₇ := (Nat.mul_le_mul_left (2^1100) h₆.le).trans_lt h₅
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,←mul_assoc 4,←mul_assoc] at h₇
  apply Nat.lt_of_mul_lt_mul_right (a:=a n)
  rw [←mult_eq]
  exact h₇

theorem flat_square_lower (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hj : 2*a (p*q*p-1)<a (p*q*p)) : 5000000<p*p := by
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
  rcases le_total q p with h|h
  · rw [mul_comm p q] at ht hm hs hl
    exact reset_pair_far he ht hq hp hp.one_lt (.inl ho') hm
      (fun s h₁ => (hs s h₁).symm) h hl
  have h₁ := reset_pair_far he ht hp hq hp.one_lt (.inl ho) hm hs h hl
  have hf := (reset_pair_flat he ht hp hq hp.one_lt (.inl ho) hm hs).2.2.1
  have h₂ := odd_square_lower he ht hp hq ho ho' hj
  rw [mul_assoc] at ht
  have h₃ := Nat.le_mul_of_pos_right (mult p p) (pos _ hp.pos)
  rw [←mult_eq] at h₃
  have hy := (mult_increasing (Nat.mul_pos hq.pos hp.pos)).monotone
  by_cases hw : p≤64
  · have h₄ := Nat.mul_le_mul_right (q*p) (show 4≤p by omega)
    have h₅ : 2^1100< mult p (q*p) := (far_q4 he (h₄.trans_lt ht) (by omega)).trans_le (hy (by omega : 4≤p))
    rw [hf] at h₅
    exact False.elim ((h₅.trans_le h₃).not_ge ((increasing.monotone
      (Nat.mul_le_mul hw hw)).trans power_cap_small))
  have h₄ := Nat.mul_le_mul_right (q*p) (show 64≤p by omega)
  have h₅ : 2^3300< mult p (q*p) := (far_sixty_four he (h₄.trans_lt ht) (by omega)).trans_le (hy (by omega : 64≤p))
  rw [hf] at h₅
  by_contra! hb
  have h₆ := (increasing.monotone hb).trans cap_five_million
  exact (h₅.trans_le h₃).not_ge (h₆.trans (by decide +kernel))

end A211384Track20
#print axioms A211384Track20.power_cap_small
#print axioms A211384Track20.far_sixty_four
#print axioms A211384Track20.flat_square_lower
