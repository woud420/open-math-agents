import A211384Track22FiniteSpanNearNoise

/-!
# Three distinct primes in the immediate predecessor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem SpanNear.three {b : Nat} (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (hb : SpanSmall x b) : ThreeDistinct d := by
  have hl := h.strict hc hv hb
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

theorem span_near_three (hp : IsPrime p)
    (hr : 1<r) (hy : 0<y) (hs : 1<s) (hc : ThreePrimesOnly p r s y) :
    modulus (p*(r*(s*y))) ≤ a (r*(s*y))*a (p*(s*y))*a (p*(r*y)) := by
  have hp' := hp.large
  have hd := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hy)
  have hv : 0<p*(r*y) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hy)
  have hu : 0<p*(s*y) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hy)
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (positive hd) (positive hu)) (positive hv))
  apply (part_spec ..).mpr
  intro i _ hl hi
  obtain ⟨j,z,hj,he,hz⟩ := prime_deletion hl hi
  apply Nat.dvd_trans (divides hz)
  rcases hc j hj ⟨z,he⟩ with rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<j) he]
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm p j] at he
    rw [←Nat.mul_left_cancel (by omega : 0<j) he]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [Nat.mul_left_comm r j,Nat.mul_left_comm p j] at he
  rw [←Nat.mul_left_cancel (by omega : 0<j) he]
  exact Nat.dvd_mul_left ..

end A211384Rounding
#print axioms A211384Rounding.SpanNear.three
#print axioms A211384Rounding.span_near_three
