import A211384Track22RecoverPriorDepthTest
import A211384Track22FiniteJointLossEntire

/-!
# Upper bound on the smaller side of a passing high-slot comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_small_side (h : Peak p q z) (hz : 257≤z) (hl : p ≤ q)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    p < 32*(2*jointLog z+6)^2 := by
  by_contra! hp
  have ha := h.orbit_round_log_square hz hp (hp.trans hl)
  have ht := h.modulus_square_high (by omega) hs hf hh
  have hu := (h.step_resets (by omega) (by omega) hs hf).1
  omega

theorem prior_axes_scale (hz : 1 < z) (hh : 512 ≤ jointBits z)
    (hp : p < 32*(2*jointLog z+6)^2) :
    JointScale p p z (3*jointBits z) 3 := by
  let H := jointBits z
  let L := jointLog z
  have hl : 2^(H-1) ≤ L := (joint_bits_lower hz (by omega)).2.1
  have hu : L ≤ 2^H := by
    unfold H L jointBits
    exact (Nat.lt_log2_self).le
  have hv : 6 ≤ L := le_trans (by decide : 6 ≤ 2^3)
    (le_trans (Nat.pow_le_pow_right (by decide) (by unfold H;omega)) hl)
  have he : 2*p+1 ≤ 2^(3*H) := by
    have ht : 2*L+6 ≤ 2^2*2^H := by omega
    have hc := Nat.pow_le_pow_left ht 2
    have ha := Nat.mul_le_mul_left 64 hc
    change p < 32*(2*L+6)^2 at hp
    apply le_trans (show 2*p+1 ≤ 64*(2^2*2^H)^2 by omega)
    rw [show 64=2^6 by decide,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold H;omega)
  have hb : 8*(3*H) ≤ 2^(H/8) := by
    have ha := joint_bits_square (by unfold H;omega : 40≤H/4)
    rw [Nat.div_div_eq_div_mul] at ha
    apply le_trans _ ha
    have ht : 128 ≤ H/4 := by unfold H;omega
    have : 8*(3*H) ≤ 96*(H/4+1) := by omega
    exact this.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,he,he,by omega,hb,?_,by decide⟩
  have hc : 200000000*3*3 ≤ L := le_trans (by decide : 200000000*3*3 ≤ 2^31)
    (le_trans (Nat.pow_le_pow_right (by decide) (by unfold H;omega)) hl)
  exact le_trans (by apply Nat.le_of_eq;ring :
    200000000*(3*H)*3 ≤ 200000000*3*3*H) (Nat.mul_le_mul_right _ hc)

theorem prior_big_bits (k : ℕ) : ∀ᶠ z : ℕ in atTop, k ≤ jointBits z := by
  filter_upwards [eventually_ge_atTop (2^(2^k)+1)] with z hz
  have hl := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^(2^k) ≤ z-1)
  have hh := Nat.le_log_of_pow_le (by decide : 1<2) hl
  rw [jointBits,jointLog,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_small_side
#print axioms A211384Rounding.LastFall.prior_axes_scale
#print axioms A211384Rounding.LastFall.prior_big_bits
