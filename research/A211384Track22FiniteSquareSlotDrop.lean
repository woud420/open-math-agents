import A211384Track22FiniteSquareSlotRatio

/-!
# Near an integral loss the earlier quotient must be very large
-/
namespace A211384Rounding

variable {p q z s t u y g P V D A B : ℕ}

private theorem ratio_drop_raw (hg : g*(y+2)≤t*(y+2+s)) (ha : P*y≤A) (hb : V*y≤B)
    (hc : t*(A*(B+D*(y+2)))<g*(P*V*((y+1)*(y+2)))) :
    D*y<(s+3)*V := by
  have hh := Nat.mul_le_mul_right (P*V*(y+1)) hg
  have hv := Nat.mul_le_mul_left t (Nat.mul_le_mul ha (Nat.add_le_add_right hb (D*(y+2))))
  apply Nat.lt_of_mul_lt_mul_right (a:=t*P*(y+2))
  linarith [Nat.zero_le (t*P*V*s), Nat.zero_le (t*P*V)]

theorem Peak.slot_drop_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+3≤a (z-1)-1)
    (hg : G p q z*(a (z-1)+2)≤T p q z*(a (z-1)+2+s)) :
    Q q z*a (z-1)<(s+3)*Q q (z-1) := by
  have hc := h.crossing (by omega)
  have hb' : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb' (.inl hs) hf
  have hk : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  have hu' : a (p*z-1)<(test p q z).first (a (z-1)+2)*(a (z-1)+2) :=
    step_side_above hp hb' hk
  have hu : 2*K p z≤(test p q z).first (a (z-1)+2) := by
    apply Nat.le_of_not_lt
    intro ht
    have hv : a (p*z-1)<K p z*(a (z-1)+2) := by
      rcases ridge_small ht with hh|hh
      · change (test p q z).first (a (z-1)+2) = 0 at hh
        rw [hh,Nat.zero_mul] at hu'
        omega
      change (test p q z).first (a (z-1)+2) = K p z at hh
      rwa [hh] at hu'
    have ha := Nat.mul_le_mul_right (Q q (z-1)) (Nat.le_trans
      (term_mono (prev_index hc.hp h.base)) (Nat.le_of_lt hv))
    rw [←quot] at ha
    have he := Nat.lt_of_lt_of_le (hc.edge hb' (.inl hs) hf)
      (Nat.mul_le_mul_left _ (h.row_area hz (.inl hs) hf))
    rw [reset_quotient hl] at he
    have h₁ := Nat.mul_le_mul_left (T p q z*K p z*2)
      (by rw [quot];exact term_mono (prev_index hc.hq h.base) :
        Q q (z-1)*a (z-1)≤a (q*z-1))
    have h₂ := Nat.mul_le_mul_left (G p q z*(a (z-1)+1)) ha
    have h₃ := Nat.mul_le_mul_right (K p z*Q q (z-1)*(a (z-1)+1)) hg
    have h₄ := Nat.mul_lt_mul_of_pos_right he (positive (by omega : 0<z-1))
    have h₅ : (a (z-1)+2+s)*(a (z-1)+1)≤2*a (z-1)^2 := by
      have := Nat.mul_le_mul_right (a (z-1)+1) hb
      have := Nat.mul_le_mul_right (a (z-1)+1) (by omega : a (z-1)-1+1=a (z-1)).le
      linarith
    have h₆ := Nat.mul_le_mul_left (T p q z*K p z*Q q (z-1)) h₅
    have h₇ := Nat.mul_le_mul_right (a (z-1)) h₁
    linarith
  have ha : T p q z*((test p q z).first (a (z-1)+2)*
      (a (q*z-1)+K q z*(a (z-1)+2)))<G p q z*previousRow p q z :=
    ridgeBound.height (g:=G p q z) (b:=a (z-1)+2) hs hu
  apply ratio_drop_raw hg (by rw [quot];exact term_mono (prev_index hc.hp h.base) :
    Q p (z-1)*a (z-1)≤a (p*z-1)) (by rw [quot];exact term_mono (prev_index hc.hq h.base) :
    Q q (z-1)*a (z-1)≤a (q*z-1))
  rw [reset_quotient hr,←Nat.mul_assoc _ (a (z-1)+1),←Nat.mul_assoc (G ..)]
  have hi := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _ (h.row_area hz (.inl hs) hf))
  refine Nat.lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hi hb')
  rw [Nat.mul_assoc (T ..),Nat.mul_right_comm (Test.first ..)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hu'))

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_drop_left
