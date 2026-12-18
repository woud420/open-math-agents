import A211384Track21RatioSquareEnd
import A211384Track21TripleAdvance

/-!
# A shifted predecessor divisor rules out a large companion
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

theorem flat_four_early (hz : 2≤z) (hu : z<1250000) :
    a (4*(z+1))≤2^1100*a z := by
  by_cases hl : 625000≤z
  · exact shifted_early hl hu
  by_cases hh : z≤142642
  · have h₀ := increasing.monotone (show 4*(z+1)≤8*z by omega)
    exact h₀.trans ((eight_cap hz hh).trans (Nat.mul_le_mul_right _ (by decide +kernel)))
  have h₀ : a (4*270000)≤2^1100*a 142642 := by
    rw [←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
    decide +kernel
  have h₁ : a (4*625000)≤2^1100*a 270000 := by
    rw [←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
    decide +kernel
  by_cases h : z<270000
  · exact (increasing.monotone (by omega : 4*(z+1)≤4*270000)).trans
      (h₀.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega))))
  exact (increasing.monotone (by omega : 4*(z+1)≤4*625000)).trans
    (h₁.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega))))

theorem flat_transfer_strict (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣q)
    (hf : mult q (p*p)=mult q p) (hj : 2*a (p*q*p-1)<a (p*q*p))
    (hx : 1<x) (hd : x∣p*p-1) :
    mult q x< mult q p := by
  obtain ⟨m,hm⟩ := hd
  have h₀ := Nat.mul_le_mul hp.two_le hp.two_le
  have hm₀ := Nat.pos_of_mul_pos_left (show 0<x*m by omega)
  have h₁ : q*(p*p-1)<p*q*p := by
    rw [mul_comm p q,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
  have h₂ := mono_product he hq.pos hx hm₀ (.inl ho)
    (by rw [mul_assoc,mul_comm m,←hm];exact h₁.trans ht)
  rw [mul_comm m,←hm] at h₂
  have h₃ := (Nat.mul_le_mul_right (a (p*p-1)) h₂)
  rw [←mult_eq q (p*p-1)] at h₃
  have h₄ := (Nat.mul_le_mul_left 2 (h₃.trans
    (increasing.monotone (show q*(p*p-1)≤p*q*p-1 by omega)))).trans_lt hj
  have h₅ : a (p*q*p)=mult q p*a (p*p) := by
    rw [mul_comm p q,mul_assoc,mult_eq q (p*p),hf]
  have hg := A211384Prong.power_modulus hp 1
  rw [pow_one,sq] at hg
  have hg' := (greedy _ (by omega : 3≤p*p)).trans hg
  have h₆ := increasing.monotone (show p≤p*p-1 by
    have := Nat.mul_le_mul_left p hp.two_le;have := hp.pos;omega)
  rw [h₅,mul_left_comm] at h₄
  exact Nat.lt_of_mul_lt_mul_right (h₄.trans_le
    (Nat.mul_le_mul_left _ (by omega : a (p*p)≤2*a (p*p-1))))

theorem flat_square_outer (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hf : mult q (p*p)=mult q p) (hj : 2*a (p*q*p-1)<a (p*q*p))
    (hl : 5000000≤q*p) (hu : p<1250000) : False := by
  have hp₀ := (odd_square_restrictions he ht hp hq ho ho' hj).1
  have hn : 4*(q*p)<N := by
    rw [mul_assoc] at ht
    exact (Nat.mul_le_mul_right _ (by omega : 4≤p)).trans_lt ht
  have h₀ : p*p-1=(p-1)*(p+1) := by rw [Nat.sub_mul,one_mul,mul_add,mul_one];omega
  obtain ⟨t,hd,ht',ht''⟩ : ∃ t : ℕ, t∣p*p-1 ∧ 4*(p-1)≤t ∧ t≤4*(p+1) := by
    rw [h₀]
    rcases (show 4∣p+1 ∨ 4∣p-1 by omega) with hd|hd
    · exact ⟨4*(p-1),by rw [mul_comm 4];exact Nat.mul_dvd_mul_left _ hd,le_rfl,by omega⟩
    exact ⟨4*(p+1),Nat.mul_dvd_mul_right hd _,by omega,le_rfl⟩
  have h₁ := flat_transfer_strict he ht hp hq ho' hf hj (by omega) hd
  have hw : 7*(q*p)≤2*(q*t) := by
    rw [mul_left_comm 7,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ := seven_halves he hn hl hw
  have h₃ := (increasing.monotone ht'').trans (flat_four_early hp.two_le hu)
  have h₄ := Nat.mul_le_mul h₁.le h₃
  rw [←mult_eq,mul_left_comm,←mult_eq] at h₄
  exact h₂.not_ge h₄

end A211384Track20
#print axioms A211384Track20.flat_four_early
#print axioms A211384Track20.flat_transfer_strict
#print axioms A211384Track20.flat_square_outer
