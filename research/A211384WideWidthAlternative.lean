import A211384WideWidthLimit

/-!
# The only non-flat exception below cubic width

At each divisor j of p−1 consider x=a(pj) and y=a((p+1)j).
A small window W<x precludes increasing the multiplier. A drop
forces the quantitative gap or W=X² and an exact tangent.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 18000

def Critical (A W X x y u v : ℕ) : Prop :=
  W=X^2 ∧ v<u ∧ ¬ NearSquare A (max W ((y-x)*(u-v)))

theorem width_alternative {A X W x y u v : ℕ}
    (hx : 2≤X) (ha : X^2∣A) (hd : X∣x) (hw : 4≤W) (hs : X∣W)
    (hs' : X-1∣W-1) (hw' : W<X^3) (hx' : W≤x)
    (hxy : x<y) (h₀ : x*u+W=A) (h₁ : y*v+1=A)
    (ht : (heightThreshold (1/1000):ℝ)≤L A/2)
    (hr : (radical A)^1000*W^4100≤A^499) :
    (u=v ∧ Flat A W x y) ∨ Forced A W x y ∨ Critical A W X x y u v := by
  have h₂ : v≤u := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_left x (show u+1≤v by omega)
    rw [mul_add,mul_one] at h₃
    have := Nat.mul_le_mul_right v hxy.le
    omega
  rcases h₂.eq_or_lt with rfl|h
  · have hv : 0<v := Nat.pos_of_mul_pos_left (show 0<y*v by omega)
    exact .inl ⟨rfl,v,hv,h₀,by omega,by rw [Nat.sub_mul];omega⟩
  by_cases hn : NearSquare A (max W ((y-x)*(u-v)))
  · have h₃ := radical_near (show 0<A by omega) (hw.trans (le_max_left ..)) ht hn
    have h₄ : W<(y-x)*(u-v) := by
      by_contra! h'
      rw [max_eq_left h'] at h₃
      exact h₃.not_ge hr
    rw [max_eq_right h₄.le] at h₃
    exact .inr (.inl ⟨_,h₄,drop_bound (by omega) hx' h₀ hxy (by omega) h,h₃⟩)
  obtain ⟨c,hc⟩ := hs
  have h₃ : X∣c*1 := by
    by_contra h'
    exact hn (scaled_twist (by omega) ha (by rw [hc,mul_comm]) hd hxy h h₀ h₁ (by omega) h')
  rw [mul_one] at h₃
  have h₄ : X^2∣W := by rw [hc,sq];exact mul_dvd_mul dvd_rfl h₃
  exact .inr (.inr ⟨isolate hx (by omega) hs' hw' h₄,h,hn⟩)

theorem all_endpoints :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      a p^2∣a (p^2) → window p<a p^3 →
      (radical (a (p^2)))^1000 * window p^4100 ≤ a (p^2)^499 →
      ∀ j : ℕ, j∣p-1 → window p≤a (p*j) →
      let A := a (p^2)
      let W := window p
      let X := a p
      let x := a (p*j)
      let y := a (p*j+j)
      let u := a (p*(p-1))/x
      let v := a (p^2-1)/y
      (u=v ∧ Flat A W x y) ∨ Forced A W x y ∨ Critical A W X x y u v := by
  have h₀ : Tendsto (fun p : ℕ => p^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 2≠0) _) tendsto_id
  filter_upwards [eventually_ge_atTop 100,
    (A211384Wide.L_atTop.comp h₀).eventually (eventually_ge_atTop
      (2*(heightThreshold (1/1000):ℝ)))] with p hp ht hpr hs ha hw' hr j hj hx' A W X x y u v
  obtain ⟨hw₀,hs₀,hs'⟩ := width_congruences hpr (by omega) hs
  have hx : 4≤a p := le_trans (show 4≤p by omega) (increasing.id_le _)
  have hw := hx.trans (Nat.le_of_dvd (show 0<window p by omega) hs₀)
  have hd : a p∣a (p*j) := term_dvd (dvd_mul_right ..)
  obtain ⟨i,hi⟩ := hj
  have hj₀ := Nat.pos_of_mul_pos_right (show 0<j*i by omega)
  have hxy := increasing (show p*j<p*j+j by omega)
  have hu : a (p*j)∣a (p*(p-1)) := term_dvd (by rw [hi,←mul_assoc];exact dvd_mul_right ..)
  have hv : a (p*j+j)∣a (p^2-1) := by
    have he : p^2-1=(p+1)*(p-1) := by simpa using Nat.pow_two_sub_pow_two p 1
    exact term_dvd ⟨i,by rw [he,hi];ring⟩
  have h₁ : x*u+W=A := by
    dsimp [x,u,W,A,window]
    rw [Nat.mul_div_cancel' hu]
    have := increasing (show p*(p-1)<p^2 by
      rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) hpr.pos)
    omega
  have h₂ : y*v+1=A := by dsimp [y,v,A];rw [Nat.mul_div_cancel' hv,hs]
  change 2*(heightThreshold (1/1000):ℝ)≤L A at ht
  exact width_alternative (by omega) ha hd hw hs₀ hs' hw' hx' hxy h₁ h₂
    (by linarith only [ht]) hr

#print axioms all_endpoints
end A211384Wide
