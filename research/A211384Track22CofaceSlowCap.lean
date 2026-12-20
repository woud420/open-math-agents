import A211384Track22CofaceSlowDoubling

/-!
# An upper bound for all early doubling quotients using an odd multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_cap (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 24≤w) (hk : 0<k) (hd : Q p (w+1)*k<b*Q p w)
    (hd₀ : 1<d) (hd₁ : 20*d≤p*q*(w+1)) :
    k*Q 2 d*a w<b*a (3*w) := by
  obtain ⟨u,v,hu,hv,ho,ha,hb,hc⟩ := slow_fit hp hq hw
  let x := u*(v*(3*w))
  have hx := Nat.le_mul_of_pos_left (v*(3*w)) hu
  have hv' := Nat.le_mul_of_pos_left (3*w) hv
  obtain ⟨m,hm,hm',hl,hr⟩ := odd_above (by omega : 0<d) (by unfold x;omega : 0<x)
  have he : 2*(m*d)<p*q*(w+1) := by unfold x at *;omega
  have hq₂ := h.before.row (by decide : 0<2) hm hd₀ (.inr hm') he
  have hg := h.before.product hu hv (by omega : 1<3*w) (.inl ho) (by omega)
  have hi := Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb)) hg
  have ht := Nat.mul_le_mul_left (Q 2 d) hi
  change _≤Q 2 d*(a x*a (3*w)) at ht
  have hs := Nat.mul_le_mul hq₂ (term_mono hl)
  rw [quot] at hs
  rw [←Nat.mul_assoc _ (a x),←quot p w] at ht
  have ht' := Nat.le_trans ht (Nat.mul_le_mul_right _ hs)
  have h₀ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h.loss (show 0<k from hk))
    (Nat.le_of_lt hd)
  have h₁ := Nat.mul_lt_mul_of_pos_right h₀ (positive
    (Nat.mul_pos (show 0<q by omega) (show 0<w+1 by omega)))
  rw [Nat.mul_right_comm (Q ..),quot,←Nat.mul_assoc p] at h₁
  have h₂ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k
    (term_mono (show 2*(m*d)≤p*q*(w+1) from Nat.le_of_lt he))) h₁
  have h₃ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k ht')
    (by rw [Nat.mul_right_comm (a (2*(m*d)))];exact Nat.mul_lt_mul_of_pos_right h₂ (positive (by omega : 0<3*w)) :
      a (2*(m*d))*a (3*w)*k<b*Q p w*a (q*(w+1))*a (3*w))
  apply Nat.lt_of_mul_lt_mul_right (a:=Q p w*a (q*(w+1)))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl :
    k*Q 2 d*a w*(Q p w*a (q*(w+1)))=Q 2 d*(Q p w*a w*a (q*(w+1)))*k))
    (Nat.lt_of_lt_of_eq h₃ (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_cap
