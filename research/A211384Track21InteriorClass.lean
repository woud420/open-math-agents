import A211384Track21InteriorTwoFar
import A211384Track21GcdGap

/-!
# The only even lower cofactors at gaps through 2500000
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

theorem simple_doubling_cap (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2*c=l) (ho : ¬2∣c) :
    mult 2 (2*(q-p)) ≤ mult 2 (q-p) := by
  have hd := h.grid_gap.1
  have hc := Nat.pos_of_mul_pos_left (show 0<2*c by rw [hl];exact h.size)
  have hf := width_start h he
  have hu := hf.height
  have h₀ := (Nat.mul_le_mul_right (q-p)
    (Nat.mul_le_mul_left l (show 2≤l+1 by omega))).trans_lt hf.top
  have h₁ := mono_product he (by decide : 0<2) (show 1<2*(q-p) by omega) hc (.inr ho)
    (by rw [hl,←mul_assoc];exact h₀)
  rw [mul_left_comm c,←mul_assoc 2,hl] at h₁
  rw [←h.cofactor.1] at h₁
  exact h₁.trans (h.doubling he).1

theorem even_small_gap (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2∣l) (ht : q-p≤2500000) :
    ∃ j : ℕ, 2≤j ∧ l=2^j := by
  obtain ⟨j,c,ho,hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show l≠0 by have := h.size;omega) 2 Nat.prime_two.ne_one
  have hj : 2≤j := by
    by_contra! hh
    have h₀ : 2*c=l := by
      interval_cases j <;> norm_num at hc <;> omega
    have h₁ := simple_doubling_cap h he h₀ ho
    have hd := (long_gap h he).1
    exact (strict_two_twice (by omega) ht).not_ge h₁
  have hc₀ : c=1 := by
    by_contra! hh
    have hh₀ : 2≤c := by omega
    exact ht.not_gt (mixed_far_two h he hc.symm hj hh₀ ho)
  rw [hc₀,mul_one] at hc
  exact ⟨j,hj,hc⟩

theorem even_small_gap_options (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2∣l) (ht : q-p≤2500000) :
    6∣q-p ∧ q-p≠l ∧
    (l=4 ∨ l=16 ∨ l=256 ∨ l=65536 ∨
      ∃ j : ℕ, 28≤j ∧ 4∣j ∧ l=2^j ∧ (16∣j → 32∣j) ∧
        ∀ d∈forbiddenExponents, ∀ z, j≠d*(2*z+1)) := by
  obtain ⟨j,hj,h₀⟩ := even_small_gap h he hl ht
  obtain ⟨h₁,h₂⟩ := aligned_gap_six h h₀ hj
  refine ⟨h₁,h₂,?_⟩
  rcases aligned_exponent_options h h₀ (by omega) with hh|hh|hh|hh|hh|⟨hh,h₃,h₄,h₅⟩
  · omega
  · exact .inl (by rw [h₀,hh];decide)
  · exact .inr (.inl (by rw [h₀,hh];decide))
  · exact .inr (.inr (.inl (by rw [h₀,hh];decide)))
  · exact .inr (.inr (.inr (.inl (by rw [h₀,hh];decide))))
  exact .inr (.inr (.inr (.inr ⟨j,hh,h₃,h₀,h₄,h₅⟩)))

end A211384Track20
#print axioms A211384Track20.simple_doubling_cap
#print axioms A211384Track20.even_small_gap
#print axioms A211384Track20.even_small_gap_options
