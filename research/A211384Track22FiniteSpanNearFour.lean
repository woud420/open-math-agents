import A211384Track22FiniteSpanNearTwo

/-!
# Four distinct primes among the immediate divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_near_delete (hp : IsPrime p) (hr : 1<r) (hs : 1<s) (hx : 0<x)
    (hc : ThreePrimesOnly p r s x) :
    K p (r*(s*x)) ≤ Q p (s*x)*Q p (r*x) := by
  have hp' := hp.large
  apply Nat.le_of_dvd (Nat.mul_pos
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<s) hx))
    (q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hx)))
  apply Classical.byContradiction
  intro he
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx)
  obtain ⟨j,y,hp,ho,hz',hn⟩ := factor_missing hp hz he
  apply hn
  refine Nat.dvd_trans (residual_dvd ..) ?_
  rcases hc j hp (Nat.dvd_trans (show j∣r*(s*x) from ⟨y,hz'⟩)
      (Nat.dvd_mul_left ..)) with rfl|rfl|rfl
  · omega
  · rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
    exact Nat.dvd_mul_right ..
  rw [Nat.mul_left_comm r j] at hz'
  rw [←Nat.mul_left_cancel (by omega : 0<j) hz']
  exact Nat.dvd_mul_left ..

theorem Prior.span_near_four {b : Nat} (hn : Prior n)
    (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (hx : 210*x≤n) (hb : SpanSmall x b) : SmallFour d := by
  have ht := h.three hc hv hb
  have ha := h.1
  by_contra hh
  obtain ⟨p,r,s,y,hp,hr,hs,hi,hj,hy,hc',he⟩ := three_without_four
    (by unfold SpanHalf at hc;omega : 0<d) ht hh
  have hp' := hp.large
  have h₁ := (h.odd hc hv ⟨hr,by rw [he];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)⟩
    (by omega)).1
  have h₂ := Nat.mul_le_mul_right (p*(s*y)) h₁
  rw [Nat.mul_left_comm r p,←he] at h₂
  have h₃ := Nat.mul_le_mul_right (p*(r*y)) (by omega : 11≤s)
  rw [Nat.mul_left_comm s p,Nat.mul_left_comm s r,←he] at h₃
  have h₄ := Nat.mul_le_mul_right (r*(s*y)) hp'
  rw [←he] at h₄
  have hs' := hs.large
  have hr' := hr.large
  have h₅ : modulus d≤a (r*(s*y))*Q p (s*y)*Q p (r*y) := by
    rw [he,←pitch hp' (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hy))]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (span_near_delete hp hr' hs' hy hc'))
      (Nat.le_of_eq (by ac_rfl))
  have h₆ := term_mono (by unfold SpanHalf at hc;omega : p*(s*y)≤28*x)
  have h₇ := term_mono (by unfold SpanHalf at hc;omega : p*(r*y)≤140*v)
  have h₈ := term_mono (by unfold SpanHalf at hc;omega : r*(s*y)≤105*x-3)
  have h₉ := h.2
  have ht' : 0<r*y := Nat.mul_pos (by omega) hy
  have ht'' : 0<s*y := Nat.mul_pos (by omega) hy
  have hq := Nat.le_trans (Nat.le_mul_of_pos_right (Q p (r*y)) (positive ht'))
    (by rw [quot];exact h₇ : Q p (r*y)*a (r*y)≤a (140*v))
  have hp'' : 48*b*Q p (s*y)≤a (28*x) := by
    by_cases hh' : 4*x≤s*y
    · rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (hb.charge hh' (by unfold SpanHalf at hc;omega)))
        (by rw [quot];exact h₆)
    have hx' : 11≤x := by unfold SpanHalf at hc;omega
    have hp₀ : p*(s*y)≤8*x := by
      by_cases hv' : p=2
      · subst p;omega
      have h₀ := h.odd hc hv ⟨hp,by rw [he];exact Nat.dvd_mul_right ..⟩ hv'
      have h₁' := h.odd hc hv ⟨hr,by rw [he];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)⟩ (by omega)
      have h₁₀ : 17≤r := by
        have := lane_small_prime hr (by omega)
        have := lane_small_prime hp (by omega)
        omega
      have h₁₁ := Nat.mul_le_mul_right (p*(s*y)) h₁₀
      rw [Nat.mul_left_comm r p,←he] at h₁₁
      omega
    have h₁' := lane_small_prime hs (by omega)
    have h₁₀ := Nat.le_mul_of_pos_right s hy
    have hm : 48≤a (s*y) := by
      have h₁₁ : 13≤s := by omega
      have h₁₂ := h.odd hc hv ⟨hs,by rw [he];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))⟩ (by omega)
      have h₁₃ := h.odd hc hv ⟨hr,by rw [he];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)⟩ (by omega)
      have := lane_small_prime hr (by omega)
      exact Nat.le_trans (by decide : 48≤a 15) (term_mono (by omega))
    rw [Nat.mul_comm 48, Nat.mul_assoc b]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_right _ hm) (Nat.le_of_eq (by rw [Nat.mul_comm,quot] : a (s*y)*Q p (s*y)=a (p*(s*y)))))) ?_
    rcases hb with rfl|⟨w,hw,hw',rfl⟩
    · rwa [Nat.one_mul]
    obtain ⟨k,hk,h₁₁,h₁₂⟩ := ceil_mul (by omega : 0<140*w)
      (Nat.mul_pos (by omega : 0<p) ht'')
    have h₁₃ := hn.product (by decide : 0<3) hk
      (by omega : 1<140*w) (.inl (by decide)) (by omega)
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<140*w))
    rw [Nat.mul_right_comm,quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁₁))
      (Nat.le_trans h₁₃ (Nat.mul_le_mul_right _ (term_mono (by omega))))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₅))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₈ hp'') hq))) h₉

end A211384Rounding
#print axioms A211384Rounding.span_near_delete
#print axioms A211384Rounding.Prior.span_near_four
