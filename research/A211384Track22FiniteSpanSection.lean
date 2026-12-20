import A211384Track22FiniteSpanLane

/-!
# A certificate for a finite prime support
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanReturn (d e i j y z : Nat) :=
  (y ≤ i ∧ z≤j) ∨ (y ≤ i ∧ SpanSection d e j z) ∨ (z≤j ∧ SpanSection d e i y)

def SpanPlan (p r s t : Nat) :=
  ∃ l i j k m f g, SpanLayout p r s t l i j k m f g ∧
    (SpanReturn (p*(r*(s*t))) (r*s) (r*t) (s*t) i j ∨
     SpanReturn (p*(r*(s*t))) (r*s) (r*t) (s*t) j i)

theorem SpanSection.mul {i j : Nat} (h : SpanSection d f i j) (hx : 0<x) :
    SpanSection (d*x) (f*x) (i*x) (j*x) := by
  obtain ⟨hf,hi,hj,hb,he⟩ := h
  have hh {u v : Nat} (ht : u≤v) := Nat.mul_le_mul_right x ht
  refine ⟨Nat.mul_pos hf hx,Nat.le_trans hi (Nat.le_mul_of_pos_right _ hx),?_,?_,?_⟩
  · simpa only [Nat.mul_assoc] using hh hj
  · simpa only [Nat.mul_assoc] using hh hb
  rcases he with ⟨ha,hc⟩|⟨ha,hc,hd⟩|⟨ha,hc,hd⟩
  · left
    exact ⟨by simpa only [Nat.mul_assoc] using hh ha,
      by simpa only [Nat.mul_assoc] using hh hc⟩
  · right;left
    exact ⟨by simpa only [Nat.mul_assoc] using hh ha,
      by simpa only [Nat.mul_assoc] using hh hc,by simpa only [Nat.mul_assoc] using hh hd⟩
  right;right
  exact ⟨by simpa only [Nat.mul_assoc] using hh ha,
    by simpa only [Nat.mul_assoc] using hh hc, by simpa only [Nat.mul_assoc] using hh hd⟩

theorem Prior.span_return (h : Prior n) {i j : Nat} (hx : 0<x)
    (hf : SpanReturn d f i j y m)
    (hh : 6≤d*x) (hn : d*x<2*n) (hn' : f*x<n) (hb : 6*w≤a (f*x))
    (hw : ThirdRange n (d*x) (w^2*(d*x)^3) 900)
    (hu : a (f*x)*a (i*x)*a (j*x)<w*a (y*x)*a (m*x)) :
    SmallerFour n (d*x) (w^2*(d*x)^3) := by
  rcases hf with ⟨ha,hc⟩|⟨ha,hc⟩|⟨ha,hc⟩
  · exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.mul_le_mul
      (by omega) (term_mono (Nat.mul_le_mul_right _ ha)))
      (term_mono (Nat.mul_le_mul_right _ hc))) hu)
  · apply h.span_section (hc.mul hx) hh hn hn' hb hw
    apply Nat.lt_of_mul_lt_mul_right (a:=a (i*x))
    rw [Nat.mul_right_comm,Nat.mul_right_comm w]
    exact Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_right _ ha))))
  apply h.span_section (hc.mul hx) hh hn hn' hb hw
  apply Nat.lt_of_mul_lt_mul_right (a:=a (j*x))
  exact Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_right _ ha)))

end A211384Rounding
#print axioms A211384Rounding.SpanSection.mul
#print axioms A211384Rounding.Prior.span_return
