import A211384Track22RecoverPriorAxes
import A211384Track22FiniteJointLossAmplified

/-!
# A uniform superpolynomial contribution at the smaller prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_part_scale (hz : 1<z) (hh : 512 ≤ jointBits z)
    (hv : a (z-1)<u^((4*(jointLimit z (3*jointBits z)+1)+8)*8))
    (hy : 2 ^ (Nat.log 2 (z-1))^2 < a (z-1)^32) (hd : d=200000000) :
    z^(jointBits z) < u^d := by
  let H := jointBits z
  let L := jointLog z
  let K := jointLimit z (3*H)
  have hl : 0 < L := (joint_bits_lower hz (by omega)).1
  have hu : z ≤ 2^(L+1) := (joint_bits_lower hz (by omega)).2.2.1
  have ht : (K+1)*H^2 ≤ 10001*(3*H)*L := joint_limit_le hz (by omega) (by omega)
  have he : (K+1)*H ≤ 30003*L := by
    apply Nat.le_of_mul_le_mul_right _ (by unfold H;omega : 0 < H)
    rw [Nat.mul_assoc,←sq]
    exact le_trans ht (by apply Nat.le_of_eq;ring)
  have hg : H*((4*(K+1)+8)*8*32) ≤ 100000000*L := by
    have hi : H ≤ 30003*L := (Nat.le_mul_of_pos_left H (by omega : 0<K+1)).trans he
    rw [show H*((4*(K+1)+8)*8*32) = 1024*((K+1)*H)+2048*H by ring]
    omega
  have ha : (L+1)*(H*((4*(K+1)+8)*8*32)) ≤ L^2*d := by
    rw [hd]
    exact le_trans (Nat.mul_le_mul (by omega : L+1≤2*L) hg) (by apply Nat.le_of_eq;ring)
  have hx := hy.trans (Nat.pow_lt_pow_left hv (by decide : 32≠0))
  rw [←Nat.pow_mul] at hx
  have he' : Nat.log 2 (z-1) = L := Nat.log2_eq_log_two.symm
  rw [he'] at hx
  apply (Nat.pow_lt_pow_iff_left (by positivity : ((4*(K+1)+8)*8*32) ≠ 0)).mp
  rw [←Nat.pow_mul,←Nat.pow_mul u,Nat.mul_comm d,Nat.pow_mul u]
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left hx (by omega : d≠0))
  apply le_trans (Nat.pow_le_pow_left hu _)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) ha

theorem prior_part :
    ∀ᶠ z : ℕ in atTop, ∀ p q, Peak p q z → p ≤ q →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) →
      z^(jointBits z) < jointStepPart p q z^200000000 := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp prior_bit_length
  obtain ⟨v,hv⟩ : ∃ i : ℕ, i = 2^11 := ⟨_,rfl⟩
  filter_upwards [prior_big_bits 512,eventually_ge_atTop (w+257+(2^v)^2)] with z hl hz
  intro p q h ht hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have h₁ : 2^v ≤ Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];omega)
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₁
  have hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1 := by
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by rw [←hv];exact h₂))
  have hg := prior_axes_scale h.base hl (prior_small_side h (by omega) ht hs hf hh)
  have ha := h.joint_precise (by omega) hs hf hh hg hj (c:=1) (u:=0) (by decide)
    (by simpa using (show 1≤a (z-1) from positive (by omega)))
  exact prior_part_scale h.base hl (ha.full_left (Nat.zero_lt_of_lt h.pair.left.large))
    (hw _ (by omega) _ h.before (by omega)) rfl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_part_scale
#print axioms A211384Rounding.LastFall.prior_part
