import A211384Track22FiniteGreedyOriginWideTallLarge

/-!
# Tracing a prime beyond an arbitrary numerical cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_tall_threshold (ht : Nat.Prime t) (hw : 0<w) :
    ∃ e,0<e ∧ w<t^e ∧ t^(e-1)≤w := by
  have hh : ∃ e,w<t^e := ⟨w,Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left ht.two_le _)⟩
  have he := Nat.find_spec hh
  have h₁ : 0<Nat.find hh := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.pow_zero] at he
    omega
  refine ⟨_,h₁,he,?_⟩
  by_contra! h
  exact Nat.not_le_of_gt (Nat.sub_lt h₁ (show 0<1 by decide)) (Nat.find_min' hh h)

theorem origin_tall_threshold_trace (ht : Nat.Prime t) (hz : 1<z)
    (hy : 0<y) (hx : 0<x) (hl : y<2^k*z)
    (he : 0<w) (hb : t^(w-1)≤b)
    (hh : a (z-1)*b^k<t^((a y).factorization t-(a x).factorization t)) :
    ∃ d,OriginHeightMinimum x z (t^w) d ∧ d∣y := by
  have hv := positive (by omega : 0<z-1)
  obtain ⟨j,hj,hY,h₁⟩ := origin_tall_threshold ht hv
  have h₂ := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hb k)
  rw [←Nat.pow_mul,←Nat.pow_add] at h₂
  have h₃ : (j-1)+(w-1)*k<(a y).factorization t-(a x).factorization t := by
    by_contra! h
    exact Nat.not_le_of_gt hh (le_trans (Nat.pow_le_pow_right ht.pos h) h₂)
  have h₄ : (a x).factorization t+(j-1)+k*(w-1)<(a y).factorization t := by
    rw [Nat.mul_comm k];omega
  have h₅ : ∀ d,0<d → d∣y →
      (a d).factorization t>(a x).factorization t+(j-1) → z≤d := by
    intro d hd _ h
    by_contra! h'
    have h₆ := Nat.le_of_dvd (positive hd) ((ht.pow_dvd_iff_le_factorization
      (positive hd).ne').mpr (show (j-1)+1≤(a d).factorization t by omega))
    rw [Nat.sub_add_cancel hj] at h₆
    exact Nat.not_le_of_gt hY (le_trans h₆ (term_mono (by omega)))
  obtain ⟨d,hd,hv,hf,hl⟩ := origin_tall_parent hy ht hl h₅ h₄
  rw [Nat.sub_add_cancel he] at hl
  have hm : ¬d∣x := fun hx'=>Nat.not_le_of_gt hf
    (le_trans (joint_value_dvd (positive (by omega)) (positive hx) (divides hx') t)
      (Nat.le_add_right ..))
  exact origin_height_minimum hd hv hm hl

end A211384Rounding
#print axioms A211384Rounding.origin_tall_threshold
#print axioms A211384Rounding.origin_tall_threshold_trace
