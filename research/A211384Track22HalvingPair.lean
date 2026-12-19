import A211384Track22HalvingGrid
import A211384Track22InterpOddStrong

/-!
# A two-prime base pays for the jump and the doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem FaceCase.binary_square (f : FaceCase 2 q r s x) (h : Peak 2 q (r*(s*x))) :
    Q 2 (r*(s*x))*a (r*(s*x))*a (2*x)=a (2*(r*x))*a (2*(s*x)) := by
  have hp := f.left.large
  have hx := f.positive
  have ht := h.pair.right.large
  have hn := lt_index ht (Nat.mul_pos (by decide : 0<2)
    (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by have := f.lt;omega : 0<s) (by omega : 0<x))))
  rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q] at hn
  have he := (f.first.tie h.before f.left f.right (Nat.ne_of_lt f.lt) (by omega)
    (by rw [Nat.mul_left_comm s 2,Nat.mul_left_comm r 2];exact hn)).2.2.1
  rw [quot,Nat.mul_left_comm 2 r,Nat.mul_left_comm 2 s,face_product he,
    Nat.mul_left_comm r 2,Nat.mul_left_comm s 2]

theorem FaceCase.binary_small (f : FaceCase 2 q r s x) (h : Peak 2 q (r*(s*x))) :
    Q 2 (r*(s*x))*a (2*x)≤a (r*(s*x)-1) := by
  have hp := f.left.large
  have hl := f.lt
  have hx := f.positive
  have hh := Nat.mul_lt_mul_of_pos_right (by omega : 2<s)
    (Nat.mul_pos (by omega : 0<r) (by omega : 0<x))
  rw [Nat.mul_left_comm s r x] at hh
  apply Nat.le_of_mul_le_mul_right _ (A211384Rounding.positive (by have := h.base;omega : 0<r*(s*x)))
  rw [Nat.mul_right_comm,f.binary_square h]
  exact Nat.mul_le_mul (term_mono (by omega)) (term_mono (Nat.mul_le_mul_right _ hp))

theorem Peak.binary_price (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hc : ¬ThreeDistinct z) :
    a z≤Q 2 (q*z)*a (z-1) ∧ 6*Q 2 z≤a (z-1) := by
  obtain ⟨r,s,x,hr,ht,hl,hx,rfl,_⟩ := h.step_nopair (by omega) hb hs hf hc
  obtain ⟨ha,hd,he⟩ := h.step_resets (by omega) hb hs hf
  have f := h.face_case hr ht hl hx hc ha hd he
  refine ⟨?_,?_⟩
  · by_cases hi : r=2
    · subst r
      exact h.interp_tiny_strong hw ht hl hx hc ha hd he
    have := hr.large
    exact h.interp_odd_strong hr ht (by omega) hl (interp_cofactor hr ht hl hx hc) hc ha he
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by
    rw [←show a 4=6 by decide]
    exact term_mono (by omega))) (f.binary_small h)

end A211384Rounding
#print axioms A211384Rounding.FaceCase.binary_square
#print axioms A211384Rounding.FaceCase.binary_small
#print axioms A211384Rounding.Peak.binary_price
