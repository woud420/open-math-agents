import A211384Track22StepLossPrice
import A211384Track22HalvingBinary

/-!
# Counting the available multiples at a scale depending on the base quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ExtraAvailable (z j m w : Nat) :=
  (j=1 ∧ m=1) ∨ ∃ v, 2≤v ∧ j*w<v*(w+2*(j+1)) ∧
    j*(2*v*(a (z-1)+2))<m*a z

theorem Peak.interp_extra_left (h : Peak p q z) (hz : 26≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hw : 0<w) (hcst : 2*w≤a (z-1)) (hi : a (p*q)*w≤Q p z*a (q*z-1)) :
    ExtraAvailable z (slots p q z) (multiplier (p*q*z)) w := by
  have hc := h.crossing (by omega)
  have hp := hc.hp
  have hq := hc.hq
  have hb : 0<a (z-1)+2 := by omega
  have hk := pitch_pos hp (by omega : 0<z)
  have hd := pitch_pos hq (by omega : 0<z)
  have hj := hc.slots_ge
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p)
    (by omega : 0<q)) (by omega : 0<z))
  rcases Nat.lt_or_ge ((test p q z).first (a (z-1)+2)) (2*K p z) with hu|hu
  · have hh := (h.step_first hz (.inl hs) hf hu).1
    exact .inl ⟨hh,by omega⟩
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  have hg' : G p q z∣K q z := by rw [←reset_quotient hr];exact Nat.gcd_dvd_right ..
  obtain ⟨v,hv⟩ : K q z∣(test p q z).second (a (z-1)+2) :=
    Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_mul_left ..)
  have hv' : 2≤v := by
    have ht : 2*K q z≤(test p q z).second (a (z-1)+2) :=
      step_both_big hg' hb hd hk hs.1 hu
    rw [hv,Nat.mul_comm (K ..)] at ht
    exact Nat.le_of_mul_le_mul_right ht hd
  refine .inr ⟨v,hv',?_,hc.step_reserve hb hs hf hu hv⟩
  have ha : a (p*z-1)<(test p q z).first (a (z-1)+2)*(a (z-1)+2) :=
    step_side_above hk hb hg
  have hy : a (q*z-1)<(test p q z).second (a (z-1)+2)*(a (z-1)+2) :=
    step_side_above hd hb hg'
  rw [hv] at hy
  rw [reset_quotient hl] at hi
  apply step_count hc.available (by omega)
  exact step_height_cost hy (Nat.le_trans (by omega) hu) hcst
    (positive (by omega)) (by rw [quot];exact Nat.le_trans (term_mono
      (prev_index hp (by omega))) (Nat.le_of_lt ha))
    (by rw [quot];exact term_mono (prev_index hq (by omega))) hi hw
    (by omega) (ridgeBound.height hs hu)

end A211384Rounding
#print axioms A211384Rounding.Peak.interp_extra_left
