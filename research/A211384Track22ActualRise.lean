import A211384Track22ActualTarget
import A211384Track22ActualGreedy

/-!
# Numerical estimates at smaller factors of a binary crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def credit : ℕ := 495654760199175120533965127

theorem value_11 : a (2^11)=5857298583837120 := by
  rw [←table_sound _ (by decide) (by decide)]
  decide +kernel

theorem value_12 : a (2^12)=1190027353278187670400 := by
  rw [←table_sound _ (by decide) (by decide)]
  decide +kernel

theorem ratio_by_terms (hb : 0 < b) (hi : a (b^i) = u) (hj : a (b^(i+1)) = u*v) :
    R b i = v := by
  apply Nat.eq_of_mul_eq_mul_right (positive (Nat.pow_pos hb (n:=i)))
  rw [R_eq,hj,hi,Nat.mul_comm]

theorem seed_ratio : R 2 11 = 203170 :=
  ratio_by_terms (by decide) value_11 (value_12.trans (by decide +kernel))

theorem seed_start : weight 2 credit 11 ≤ R 2 11^(11-3) := by
  rw [seed_ratio,weight,value_11]
  decide +kernel

theorem seed_power : 200000^(11-3) ≤ weight 2 credit 11 := by
  rw [weight,value_11]
  decide +kernel

theorem seed_new : a 2048 ≤ 200000^3 := by
  rw [show 2048 = 2^11 by rfl,value_11]
  decide +kernel

theorem smaller_binary (hp : 8 ≤ p) (hu : p < 1024) :
    ∃ k, 3 ≤ k ∧ k ≤ 9 ∧ 2^k ≤ p ∧ a p ≤ 200000^(k-2) := by
  by_cases h3 : p < 16
  · refine ⟨3,by decide,by decide,by omega,(term_mono (by omega : p ≤ 16)).trans ?_⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h4 : p < 32
  · refine ⟨4,by decide,by decide,by omega,(term_mono (by omega : p ≤ 32)).trans ?_⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h5 : p < 64
  · refine ⟨5,by decide,by decide,by omega,(term_mono (by omega : p ≤ 64)).trans ?_⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h6 : p < 128
  · refine ⟨6,by decide,by decide,by omega,(term_mono (by omega : p ≤ 128)).trans ?_⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h7 : p < 256
  · refine ⟨7,by decide,by decide,by omega,(term_mono (by omega : p ≤ 256)).trans ?_⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h8 : p < 512
  · refine ⟨8,by decide,by decide,by omega,(term_mono (by omega : p ≤ 512)).trans ?_⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h9 : p < 1024
  · refine ⟨9,by decide,by decide,by omega,(term_mono (by omega : p ≤ 1024)).trans ?_⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.seed_start
#print axioms A211384Rounding.LastFall.seed_power
#print axioms A211384Rounding.LastFall.seed_new
#print axioms A211384Rounding.LastFall.smaller_binary
