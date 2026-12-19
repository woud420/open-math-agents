import A211384Track22FourOddRepeat

/-!
# Two compressed costs at a common base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option exponentiation.threshold 3000

theorem Prior.fo_two_max (h : Prior n) (hd : HighAt t d)
    (hx : 1<x) (hy : 1<y) (hu : p*x≤p*y) (ht : 2*(p*y)≤t)
    (hv : 2^608028≤p) (hn : 2*(p*t)<n)
    (hc : Q 2 (p*y)≤b) (hf : Q 2 t≤b)
    (hm : Q p t≤b*(Q p y*Q p x)) : Q 2 d≤b^2500 := by
  obtain ⟨j,hj,h₁,h₂⟩ := fo_log_blocks hv
  have hl := hd.large
  have hw := hd.bound
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<t)) hf
  have h₀ := Nat.pow_pos (by decide : 0<2) (n:=608028)
  have hh := Nat.le_mul_of_pos_left t (by omega : 0<p)
  have he := Nat.mul_pos (Nat.pow_pos hb (n:=4))
    (q_pos (by decide : 0<2) (by omega : 0<d))
  have h₃ : ∀ i, 1<i → 400000*i≤p*y → Q 5 i≤b^4*Q 2 d := by
    intro i hi hh'
    obtain ⟨w,hw',h₅,h₆⟩ := h.fo_middle (by omega) ht (by omega) hc hf hi
    exact Nat.le_trans h₆ (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide))
      (hd.best w hw' h₅))
  obtain ⟨i,hi,hi',ha⟩ := fo_endpoint hy (by decide : 1<5) (by decide)
    (by decide : 2^304≤5^131) h₁ h₂ (by omega : p*y≤t) he h₃
  obtain ⟨k,hk,hk',hb'⟩ := fo_endpoint hx (by decide : 1<5) (by decide)
    (by decide : 2^304≤5^131) h₁ h₂ (by omega : p*x≤t) he
    (fun v hv hv' => h₃ v hv (Nat.le_trans hv' hu))
  have h₄ := Nat.mul_le_mul ha hb'
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add] at h₄
  have h₅ := Nat.le_trans h₄ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left (Q foWidth i) (Nat.le_mul_of_pos_right _
      (q_pos (by decide : 0<foWidth) (by omega : 0<k)))))
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right he (by omega : 131*j+131*j≤303*j)))
  have h₇ := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2)
    (by omega : 304*j-1000+1004≤304*j+28)) h₁
  have ht' := h.fo_insert hi hi' hk hk' hk hk' hd h₇ hn
  have ha' := Nat.le_trans hm (Nat.mul_le_mul_left _ h₆)
  have hp' := q_pos (by decide : 0<foWidth) (by omega : 0<k)
  have hf' := Nat.mul_pos (q_pos (by decide : 0<foWidth) (by omega : 0<i))
    (Nat.mul_pos hp' hp')
  exact fo_bound hb (q_pos (by decide) (by omega)) hj (tri_fee_cancel hf' ht' ha')

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_two_max
