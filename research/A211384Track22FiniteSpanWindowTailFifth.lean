import A211384Track22FiniteSpanWindowTailFour

/-!
# Eliminating predecessors supported by four primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_tail_odd {b : Nat} (h : Prior n) (hb : SpanTailPay x v b)
    (hn : 210*x≤n) (hd : p*(r*(s*(t*y)))<105*x)
    (hp : IsPrime p) (hr : 1<r) (hs : 1<s) (ht : 1<t)
    (hi : 11≤p) (hj : p<r) (hk : r<s) (hl : s<t) (hy : 0<y)
    (hc : SpanSupport p r s t y) (hv : x≤13*v) :
    48*modulus (p*(r*(s*(t*y))))*b≤a (105*x-3)*a (28*x)*a (140*v) := by
  have h₀ := Nat.mul_le_mul_right (r*(s*(t*y))) hi
  have h₁ := term_mono (by omega : r*(s*(t*y))≤140*v)
  have h₂ := Nat.mul_le_mul (by omega : 12≤r) (Nat.mul_le_mul (by omega : 13≤s) hy)
  have h₃ := Nat.mul_le_mul_right (p*(r*(s*y))) (by omega : 14≤t)
  rw [Nat.mul_left_comm t p,Nat.mul_left_comm t r,Nat.mul_left_comm t s] at h₃
  have hu' := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (r*(s*y)) (by omega : p≤t))
  rw [Nat.mul_left_comm t r,Nat.mul_left_comm t s] at hu'
  have h₄ := hb.upper p (r*(s*y)) (by omega) (by omega) (by omega) (by omega)
  have h₅ := Nat.mul_le_mul (by omega : 13≤s) (Nat.mul_le_mul (by omega : 1≤t) hy)
  have h₆ := Nat.mul_le_mul_right (s*(t*y)) hj
  rw [Nat.succ_mul] at h₆
  have h₇ := Nat.mul_le_mul_left p h₆
  rw [Nat.mul_add] at h₇
  have h₈ := Nat.le_mul_of_pos_left (s*(t*y)) (by omega : 0<p)
  have h₉ := h.product (by omega : 0<p) (by omega : 0<p)
    (by omega : 1<s*(t*y)) (.inl (odd_prime_not_even hp (by omega))) (by omega)
  have h₁₀ : Q p (s*(t*y))*Q p (r*(t*y))≤a (105*x-3) := by
    have ht' := Nat.mul_pos (by omega : 0<t) hy
    have hr' := Nat.mul_pos (by omega : 0<r) ht'
    have hu := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (t*y) hk.le)
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<s*(t*y)))
    rw [Nat.mul_right_comm,quot]
    apply Nat.le_trans _ (Nat.le_trans h₉ (Nat.mul_le_mul_right _ (term_mono (by omega))))
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive hr'))
      (by rw [quot];exact term_mono hu))
  have ha : 0<r*(s*(t*y)) := Nat.mul_pos (by omega) (by omega)
  rw [←pitch hp.large ha]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (span_delete hp hr hs ht hy hc)))) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_le_mul (Nat.mul_le_mul h₁₀ h₄) h₁))

theorem Prior.span_tail_even {b : Nat} (h : Prior n) (_hc' : SpanHalf x v)
    (hb : SpanTailPay x v b) (hx : 11≤x) (hn : 210*x≤n)
    (hd : 2*(r*(s*(t*y)))<105*x)
    (hi : 11≤r) (hj : r<s) (hl : 17≤s) (ht : 19≤t)
    (hy : 0<y) (hc : SpanSupport 2 r s t y) :
    48*modulus (2*(r*(s*(t*y))))*b≤a (105*x-3)*a (28*x)*a (140*v) := by
  have h₀ := term_mono (by omega : r*(s*(t*y))≤105*x-3)
  have h₁ := Nat.mul_le_mul_right (s*(t*y)) hi
  have h₂ := Nat.mul_le_mul_right (r*(t*y)) hl
  have h₃ := Nat.mul_le_mul_right (r*(s*y)) ht
  rw [Nat.mul_left_comm s r] at h₂
  rw [Nat.mul_left_comm t r,Nat.mul_left_comm t s] at h₃
  have h₄ := Nat.mul_le_mul hi (Nat.mul_le_mul hl hy)
  have h₅ := hb.lower (r*(s*y)) (by omega) (by omega)
  have h₆ := Nat.mul_pos (by omega : 0<t) hy
  have h₇ := h.five_pair (by omega : 1<r) hj h₆
    (by omega : 4*(s*(t*y))+6≤28*x) (by omega) (by omega)
  have h₈ := Nat.mul_pos (by omega : 0<r) h₆
  have h₉ := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive h₈)) h₇
  have ha := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) h₆)
  rw [←pitch twoPrime.large ha]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (span_delete twoPrime (by omega) (by omega) (by omega) hy hc))))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₀ h₉) h₅))

theorem Prior.span_tail_fifth {b : Nat} (h : Prior n) (hc : SpanHalf x v)
    (hv : 0<v) (hn : 210*x≤n) (hb : SpanTailPay x v b) (hd : SpanNear x v b d) :
    FifthFactor d := by
  have hx : 11≤x ∧ x≤13*v := by clear hb;unfold SpanHalf at hc;omega
  have hi := hd.1
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs⟩ := h.span_tail_four hd hc hv hn hb
  obtain ⟨y,he⟩ := fp.four fr fs ft hp hr hs
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at he
  have hh : 0<p*(r*(s*(t*y))) := by omega
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hh)))
  have h₀ := fp.prime.large
  have h₁ := hd.ordered hc hv fr fs ft (by omega) hr hs
  by_cases hc' : SpanSupport p r s t y
  · have hh' := hd.2
    rw [he] at hh'
    by_cases ht : p=2
    · subst p
      exact False.elim (Nat.not_lt_of_ge (h.span_tail_even hc hb hx.1 hn (by omega)
        h₁.1 hr h₁.2.1 h₁.2.2 hy hc') hh')
    exact False.elim (Nat.not_lt_of_ge (h.span_tail_odd hb hn (by omega)
      fp.prime fr.prime.large fs.prime.large ft.prime.large (hd.odd hc hv fp ht).1
      hp hr hs hy hc' hx.2) hh')
  unfold SpanSupport at hc'
  push Not at hc'
  obtain ⟨j,hj,hj',hj'',ha,hb',hd'⟩ := hc'
  have hf : Factor d j := ⟨hj,by rw [he];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
  exact five_ordered fp fr fs ft hf hp hr hs hj' ha hb' hd'

end A211384Rounding
#print axioms A211384Rounding.Prior.span_tail_odd
#print axioms A211384Rounding.Prior.span_tail_even
#print axioms A211384Rounding.Prior.span_tail_fifth
