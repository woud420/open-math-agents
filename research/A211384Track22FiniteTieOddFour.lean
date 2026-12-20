import A211384Track22FiniteTieOddFit

/-!
# An earlier modulus with at least five distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_three_fit (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (hs : IsPrime s) (hl : 7≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : p*(r*(s*(t*x)))≤42*y) (hn : 42*y<n) :
    a (p*(s*(t*x)))*a (p*(r*(t*x)))*a (p*(r*(s*x)))≤
      a (21*y)*a (14*y)*a (s*(t*x)) := by
  by_cases he : (p=7 ∧ r=11) ∨ (p=11 ∧ r=13)
  · exact h.tie_offset_small hs hj hk hx hd hn he
  have hr' := lane_small_prime hr (by omega)
  obtain ⟨j,k,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := tie_fit_pair hp hr hl hi (by omega) he
  have ht := Nat.mul_le_mul (by omega : 2≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)
  have h₈ := Nat.mul_le_mul_right (s*(t*x)) h₅
  have h₉ := Nat.mul_le_mul_right (s*(t*x)) h₇
  simp only [Nat.mul_assoc] at h₈ h₉
  rw [Nat.mul_left_comm k j (j*(s*(t*x)))] at h₉
  have ha := h.corner_cube (by omega : 1<s*(t*x)) h₁ h₂ h₃ h₆ (by omega) (by omega)
  have hb := Nat.mul_le_mul_right (s*(t*x)) h₄
  rw [Nat.mul_assoc] at hb
  have hc := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (t*x) (Nat.le_of_lt hj))
  have he := Nat.mul_le_mul_left p (Nat.mul_le_mul_left r
    (Nat.mul_le_mul_right x (Nat.le_of_lt hk)))
  rw [Nat.pow_succ,Nat.pow_two] at ha
  exact Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (term_mono hb) (term_mono (Nat.le_trans hc hb)))
    (term_mono (Nat.le_trans he (Nat.le_trans hc hb)))) (Nat.le_trans ha
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

theorem Prior.tie_bound (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x) (hc : SpanSupport p r s t x)
    (hd : p*(r*(s*(t*x)))≤42*y) (hn : 42*y<n) :
    8*(p*(r*(s*(t*x))))*modulus (p*(r*(s*(t*x))))≤a (21*y)*a (14*y)*a (10*y) := by
  have hl := hp.large
  have hf := lane_small_prime hs (by omega)
  have hu := Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) hx)
  apply Nat.le_of_mul_le_mul_right _ (positive hu)
  apply Nat.le_trans (corner_lcm hp hi hj hk (by omega) hx hc)
  by_cases he : p=2
  · subst p
    have hb := h.tie_even hr hs ht hi hj hk hx hd hn
    have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤21*y)) hb
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  by_cases hh : p<7
  · have hb := h.tie_small hp hr hs ht (by omega) hh hi hj hk hx hd hn
    have hv := Nat.mul_le_mul_right (r*(s*(t*x))) (by omega : 3≤p)
    have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤14*y)) hb
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  have hb := h.tie_three_fit hp hr hs (by omega) hi hj hk hx hd hn
  have hv := Nat.mul_le_mul_right (r*(s*(t*x))) (by omega : 5≤p)
  have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤10*y)) hb
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))

theorem Prior.tie_five (h : Prior n) (hy : 192≤y) (hn : 42*y<n)
    (hd : 21*y<d) (he : d≤42*y)
    (hu : a (21*y)*a (14*y)*a (10*y)<8*d*modulus d) : FifthFactor d := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hr,hs,ht⟩ := h.tie_odd_four hy hn hd he hu
  obtain ⟨x,hx⟩ := fp.four fr fs ft hr hs ht
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hh : 0<p*(r*(s*(t*x))) := by omega
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hh)))
  by_cases hc : SpanSupport p r s t x
  · subst d
    exact False.elim (Nat.not_lt_of_ge (h.tie_bound fp.prime fr.prime fs.prime ft.prime
      hr hs ht hx' hc he hn) hu)
  unfold SpanSupport at hc
  push Not at hc
  obtain ⟨j,hj,hj',hj'',ha,hb,hd'⟩ := hc
  have hf : Factor d j := ⟨hj,by rw [hx];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
  exact five_ordered fp fr fs ft hf hr hs ht hj' ha hb hd'

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_three_fit
#print axioms A211384Rounding.Prior.tie_bound
#print axioms A211384Rounding.Prior.tie_five
