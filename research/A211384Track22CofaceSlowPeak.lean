import A211384Track22CofaceSlowCap

/-!
# Every large pair at a peak caps doubling by one tripling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_peak_fit (hp : 60≤p) (hq : 60≤q) (hw : 24≤w) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧
      p*w≤u*(3*w) ∧ q*w≤v*(3*w) ∧ 5*(u*(v*(3*w)))≤2*(p*q*w) := by
  have hx : 0<3*w := by omega
  obtain ⟨u,hu,ho,ha,hb⟩ := offset_odd_ceil (Nat.mul_pos
    (show 0<p by omega) (show 0<w by omega)) hx
  obtain ⟨v,hv,hc,hd⟩ := ceil_mul hx (Nat.mul_pos (show 0<q by omega)
    (show 0<w by omega))
  refine ⟨u,v,hu,hv,ho,ha,hc,?_⟩
  have he := Nat.mul_le_mul_right w hp
  have hf := Nat.mul_le_mul_right w hq
  have hi : 10*(u*(3*w))≤11*(p*w) := by omega
  have hj : 20*(v*(3*w))≤21*(q*w) := by omega
  have hu' : 30*u≤11*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [show 30=10*3 by decide,show 10*3*u*w=10*(u*(3*w)) by ac_rfl,Nat.mul_assoc 11]
    exact hi
  have ht := Nat.mul_le_mul hu' hj
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 11,←Nat.mul_assoc p] at ht
  omega

theorem Peak.slow_peak (h : Peak p q z) (hp : 60≤p) (hq : 60≤q)
    (hz : 24≤z) (hd₀ : 1<d) (hd₁ : 20*d≤p*q*z) :
    Q 2 d*a z<a (3*z) := by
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
  have hi' := (value_top (by omega : 0<q) (by omega : 0<z)).mp h.loss
  unfold value at hi'
  have hh := Nat.lt_of_le_of_lt ht' (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_le_of_lt (term_mono (Nat.le_of_lt he)) hi') (positive (by omega)))
  rw [show Q 2 d*(Q p z*a z*a (q*z))=Q p z*a (q*z)*(Q 2 d*a z) by ac_rfl] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

end A211384Rounding
#print axioms A211384Rounding.slow_peak_fit
#print axioms A211384Rounding.Peak.slow_peak
