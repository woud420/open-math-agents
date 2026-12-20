import A211384Track22FiniteSquareSlotInterior

/-!
# Charging each side against the preceding row

The same estimate can account for the entire interior increase on
one side and a quotient on the other side at the same time.
-/
namespace A211384Rounding

variable {p q z s t g A B P V y d u : ℕ}

private theorem remainder_left_raw (hg : g*(y+2)≤t*(y+2+s))
    (ha : P*y≤A) (hb : V*y≤B) (hu : A<u*(y+2))
    (hh : t*(u*(B+d*(y+2)))<g*(P*V*(y+1))) :
    d*A<(s+3)*(P*V) := by
  have hh₁ := Nat.mul_le_mul_right (P*V*(y+1)) hg
  have hh₂ := Nat.mul_le_mul_left t (Nat.mul_le_mul ha hb)
  have hh₃ := Nat.mul_le_mul_right (t*(B+d*(y+2))) (Nat.le_of_lt hu)
  have hh₄ := Nat.mul_lt_mul_of_pos_right hh (by omega : 0<y+2)
  apply Nat.lt_of_mul_lt_mul_right (a:=t*(y+2))
  linarith [Nat.zero_le (t*P*V*s), Nat.zero_le (t*P*V)]

theorem Peak.remainder_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hb : s+3≤a (z-1)-1)
    (hg : G p q z*(a (z-1)+2)≤T p q z*(a (z-1)+2+s)) :
    Q q z*a (p*z-1)<(s+3)*(Q p (z-1)*Q q (z-1)) := by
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
  rw [←reset_quotient hr] at ha
  exact remainder_left_raw hg (by rw [quot];exact term_mono (prev_index hc.hp h.base))
    (by rw [quot];exact term_mono (prev_index hc.hq h.base)) hu'
    (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _ (h.row_area hz (.inl hs) hf)))

end A211384Rounding
#print axioms A211384Rounding.Peak.remainder_left
