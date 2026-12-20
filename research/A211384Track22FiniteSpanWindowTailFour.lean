import A211384Track22FiniteSpanWindowTailPay
import A211384Track22FiniteSpanNearMinimum

/-!
# Eliminating predecessors supported by up to three primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem SpanNear.tail_strict {b : Nat} (h : SpanNear x v b d) (hb : SpanTailPay x v b) :
    a (105*x-3)*a (28*x)<modulus d := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a (140*v))
  refine Nat.lt_of_lt_of_le h.2 ?_
  rw [Nat.mul_comm 48,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hb.paid

theorem SpanNear.tail_three {b : Nat} (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (hb : SpanTailPay x v b) : ThreeDistinct d := by
  have hl := h.tail_strict hb
  have hi := h.1
  have hx : 11≤x := by unfold SpanHalf at hc;omega
  have hd : 1<d := by omega
  by_contra hh
  rcases one_or_two hd with ⟨p,y,hp,hy,rfl,ho⟩|⟨p,r,y,hp,hr,hpr,hy,rfl⟩
  · rw [←pitch hp.large hy,modulus_repeated hp hy ho,Nat.one_mul] at hl
    have := Nat.mul_le_mul_right y hp.large
    exact Nat.not_lt_of_ge (Nat.le_trans (term_mono (by omega : y≤105*x-3))
      (Nat.le_mul_of_pos_right _ (positive (by omega)))) hl
  have hp' := hp.large
  have hr' := h.odd hc hv ⟨hr,Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)⟩
    (by omega)
  have hz := Nat.mul_le_mul_right (r*y) hp'
  have ht := Nat.mul_le_mul_right (p*y) hr'.1
  rw [Nat.mul_left_comm r p] at ht
  have hm := Nat.le_of_dvd (pair_pos (by omega) (by omega) hy)
    (offset_cover_pair hp hr (all_or_extra hp hr (by omega) hh))
  have h₁ := Nat.mul_pos (by omega : 0<r) hy
  have h₂ := Nat.mul_pos (by omega : 0<p) hy
  have hn : L p r y≤a (r*y)*a (p*y) := Nat.le_of_dvd (Nat.mul_pos (positive (by omega))
    (positive (by omega))) (Nat.lcm_dvd (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..))
  exact Nat.not_lt_of_ge (Nat.le_trans hm (Nat.le_trans hn
    (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))) hl

theorem Prior.span_tail_four {b : Nat} (_hn : Prior n)
    (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (_hx : 210*x≤n) (hb : SpanTailPay x v b) : SmallFour d := by
  have ht := h.tail_three hc hv hb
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

    have h₀ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (s*y) hi.le)
    rw [←he] at h₀
    have h₁' := lane_small_prime hs (by omega)
    have h₁₀ := Nat.le_mul_of_pos_right s hy
    have hm : 15≤s*y := by
      have h₁₁ : 13≤s := by omega
      have h₁₂ := h.odd hc hv ⟨hs,by rw [he];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))⟩ (by omega)
      have h₁₃ := h.odd hc hv ⟨hr,by rw [he];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)⟩ (by omega)
      have := lane_small_prime hr (by omega)
      omega
    exact hb.upper p (s*y) (by omega) hm (by omega) (by unfold SpanHalf at hc;omega)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₅))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₈ hp'') hq))) h₉

end A211384Rounding
#print axioms A211384Rounding.SpanNear.tail_strict
#print axioms A211384Rounding.SpanNear.tail_three
#print axioms A211384Rounding.Prior.span_tail_four
