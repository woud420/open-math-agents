import A211384Track22CofaceSlowPeak

/-!
# Keeping the exact quotient ratio in the peak comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_peak_ratio (h : Peak p q z) (hp : 60≤p) (hq : 60≤q)
    (hz : 24≤z) (hd₀ : 1<d) (hd₁ : 20*d≤p*q*z) :
    Q 2 d*Q p z<Q 3 z*Q p (q*z) := by
  obtain ⟨u,v,hu,hv,ho,ha,hb,hc⟩ := slow_peak_fit hp hq hz
  let x := u*(v*(3*z))
  have hx := Nat.le_mul_of_pos_left (v*(3*z)) hu
  have hv' := Nat.le_mul_of_pos_left (3*z) hv
  obtain ⟨m,hm,hm',hl,hr⟩ := odd_above (by omega : 0<d) (by unfold x;omega : 0<x)
  have he : 2*(m*d)<p*q*z := by unfold x at *;omega
  have hq₂ := h.before.row (by decide : 0<2) hm hd₀ (.inr hm') he
  have hg := h.before.product hu hv (by omega : 1<3*z) (.inl ho) (by omega)
  have hi := Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb)) hg
  have ht := Nat.mul_le_mul_left (Q 2 d) hi
  change _≤Q 2 d*(a x*a (3*z)) at ht
  have hs := Nat.mul_le_mul hq₂ (term_mono hl)
  rw [quot] at hs
  rw [←Nat.mul_assoc _ (a x),←quot p z] at ht
  have ht' := Nat.le_trans ht (Nat.mul_le_mul_right _ hs)
  have he' := gap (Nat.le_of_lt he)
  have hh := Nat.lt_of_le_of_lt ht' (Nat.mul_lt_mul_of_pos_right
    (by omega : a (2*(m*d))<a (p*q*z)) (positive (by omega)))
  rw [Nat.mul_assoc p q,←quot p (q*z),←quot 3 z] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a z*a (q*z))
  rw [show Q 2 d*Q p z*(a z*a (q*z))=Q 2 d*(Q p z*a z*a (q*z)) by ac_rfl,
    show Q 3 z*Q p (q*z)*(a z*a (q*z))=Q p (q*z)*a (q*z)*(Q 3 z*a z) by ac_rfl]
  exact hh

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_peak_ratio
