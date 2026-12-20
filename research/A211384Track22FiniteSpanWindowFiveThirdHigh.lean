import A211384Track22FiniteSpanWindowFiveThirdFront

/-!
# A uniform ternary estimate outside multiples of 2310 and 2730
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_five_third_high (h : Prior n) (hv' : 2∣v) (hf : ¬2310∣3*v) (hg : ¬2730∣3*v)
    (hv : 100≤v) (hn : 3*v≤n)
    (ha : a (3*v)=modulus (3*v)) (hb : a (2*(3*v))=modulus (2*(3*v)))
    (ht : ¬SpanFiveWindow 1296 (3*v)) :
    8*a (2*(3*v))≤a (3*v-1)^3 := by
  have he : SpanAbove (3*v) 3 := fun _ _ ht=>ht
  have hp := threePrime
  obtain ⟨l,ho,hl⟩ := span_odd_set (by omega : 2<3) (by omega : 0<v) he
  have h₇ : 3*3<2*v := by omega
  have h₈ : 1<2*v/3 := (Nat.le_div_iff_mul_le (by omega : 0<3)).mpr (by omega)
  have h₉ := Nat.div_le_self (2*v) 3
  obtain ⟨ho',hs⟩ := span_five_virtual ⟨hp,v,rfl⟩ (by omega) (by omega : 0<2*v)
    (fun _ hi=>hl.entry (by omega) (by omega) hi) ho ht (by
      intro i hi
      obtain ⟨r,_,hr,er,_⟩ := hl.entry (by omega) (by omega) hi
      exact span_virtual_lt (by omega) h₇ hr er)
  have h₁ := h.span_five_window_full (m:=1) (by decide : 0<3) (.inr ⟨by decide,rfl⟩) hs ho' h₈
    (by omega) (by
      intro i hi
      obtain ⟨_,_,_,_,hi⟩ := hl.entry (by omega) (by omega) hi
      exact hi) (by
        intro front hm hw hy u _ hu hi
        rw [Nat.one_mul]
        exact (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
          (h.span_window_five_third hn hv hv' hf hg hl hm hw hy (by omega) hi))
  rw [Nat.one_mul] at h₁
  have h₂ := (Nat.le_div_iff_mul_le (by decide : 0<3)).mp h₁
  have h₃ := q_pos (by omega : 0<3) (by omega : 0<v/2)
  have h₄ := Nat.le_of_dvd (Nat.mul_pos h₃ (Nat.mul_pos (positive (by omega : 0<2*v))
    (fee_pos (by omega) (by omega : 0<2*v) (by
      intro i hi
      obtain ⟨r,hr,hh,he⟩ := (hl i).mp hi
      exact ⟨r,hr,by omega,he⟩)))) (hl.consecutive hp (by omega) (by omega) he ha hb)
  have h₅ := Nat.mul_lt_mul_of_pos_left (by omega : v/2<v) (by omega : 0<3)
  have h₆ := Nat.mul_le_mul (term_mono (by omega : 2*v≤3*v-1))
    (Nat.mul_le_mul (term_mono (by omega : 3*(v/2)≤3*v-1)) h₂)
  rw [←quot 3 (v/2)] at h₆
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v/2))
  rw [Nat.pow_succ',Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 8≤a 2*3) h₄))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_five_third_high
