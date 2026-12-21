import A211384Track22FiniteGreedyOriginCapCover

/-!
# A common exponential margin remains after removing the repeated-prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCapSide (z : Nat) := jointLog z/6
def originCapStart (z : Nat) := originCapSide z+20*jointBits z+2+originCapSide z
def originCapLevel (z : Nat) := (originCapSide z-24*jointBits z)*originCapSide z
def originCapPower (z : Nat) := 20*jointBits z+1

theorem origin_cap_depth (hz : 1<z) (hh : 72≤jointBits z) :
    3000000*jointBits z≤jointLog z ∧ originCapSide z<2^(jointBits z) ∧
    24*jointBits z≤originCapSide z ∧
    originCapSide z+1+(originCapStart z+originCapStart z)≤jointLog z ∧
    originCapSide z+20*jointBits z+3≤originCapStart z+originCapStart z ∧
    2^(jointLog z)≤z-1 := by
  have h₁ := (origin_scale_limits hz hh).1
  rw [originRateCut,Nat.le_div_iff_mul_le (by omega)] at h₁
  have h₂ : jointLog z<2^(jointBits z) := Nat.lt_log2_self
  unfold originCapStart originCapSide
  exact ⟨by omega,by omega,by omega,by omega,by omega,Nat.log2_self_le (by omega)⟩

theorem Prior.origin_caps_margin (h : Prior n) (hn : z≤n) (hp : IsPrime p)
    (hz : 1<z) (ha : a z=modulus z) (hl : 2≤(originCaps p z).card) (hh : 72≤jointBits z) :
    2^originCapLevel z * originCapsGap p z^originCapPower z ≤ a (z-1)^originCapPower z := by
  have hz' := Nat.zero_lt_of_lt hz
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := origin_cap_depth hz hh
  let y := 2^(originCapStart z+originCapStart z)
  have hv : 2^originCapLevel z*a y^originCapPower z≤a (z-1)^originCapPower z := by
    apply h.dilation_interval (Nat.two_pow_pos _) (by omega) (by omega) h₁ h₂
      (Nat.pow_le_pow_right (by decide) h₄)
    rw [←Nat.pow_add]
    exact le_trans (Nat.pow_le_pow_right (by decide) h₃) h₅
  by_cases he : p∣z
  · obtain ⟨x,hx⟩ := he
    obtain ⟨u,hu,hd,hm,hw⟩ := origin_caps_omit hp hz' ha hl hx
    have hx' := Nat.pos_of_mul_pos_left (hx ▸ hz')
    have ht : x<z := by rw [hx];exact lt_index hp.large hx'
    have hw' := Nat.le_of_dvd (positive hx') hw
    rcases Nat.le_total x y with hxy|hyx
    · exact le_trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (le_trans (Nat.le_mul_of_pos_right _ (positive hu))
          (le_trans hw' (term_mono hxy))) _)) hv
    have hu' : 2^originCapStart z≤u := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      rw [pow_two,←Nat.pow_add]
      exact le_trans hyx hm
    have hu'' := Nat.le_of_dvd hx' hd
    have hu₀ : 2^originCapLevel z ≤ a u^originCapPower z :=
      h.dilation_height (by omega) (by omega) h₁ h₂ hu'
    rw [Nat.mul_comm]
    apply le_trans (Nat.mul_le_mul_left _ hu₀)
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (le_trans hw' (term_mono (by omega))) _
  have he' : originCapsGap p z∣1 := origin_caps_miss hp hz' ha
    (fun i hi=>False.elim (he ⟨i,hi⟩))
  rw [Nat.eq_one_of_dvd_one he']
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (positive (Nat.two_pow_pos _)) _)) hv

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_caps_margin
