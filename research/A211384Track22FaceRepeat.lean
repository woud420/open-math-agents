import A211384Track22FaceCrossed

/-!
# A repeated direction gives a second peak on the two primes of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Face.symm (hf : Face r s x) : Face s r x := by
  rw [Face,Nat.mul_left_comm,L,Nat.lcm_comm]
  exact hf

theorem Peak.face_repeat (h : Peak r q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hi : r≠s) (hx : 1<x) (hf : Face r s (r*x)) :
    Peak r s (q*(r*x)) ∧ Q r (q*(r*x))=Q r (r*x) := by
  have hp := hr.large
  have hq := h.pair.right.large
  have hh := hs.large
  have hl := lt_index hp (by omega : 0<x)
  have hn := lt_index hq (Nat.mul_pos (by omega : 0<r)
    (by have := h.base;omega : 0<r*(s*x)))
  rw [Nat.mul_left_comm q r,←Nat.mul_assoc r q] at hn
  have ht := (hf.tie h.before hr hs hi (by omega)
    (by rw [Nat.mul_left_comm s r];exact hn)).2.2.1
  rw [Nat.mul_left_comm r s] at h
  have he := h.chain hs (by omega) (by omega)
  exact ⟨h.change hs (by omega) (by omega) ht.symm,by omega⟩

theorem Peak.face_repeat_right (h : Peak s q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hi : r≠s) (hx : 1<x) (hf : Face r s (s*x)) :
    Peak r s (q*(s*x)) ∧ Q s (q*(s*x))=Q s (s*x) := by
  rw [Nat.mul_left_comm r s] at h
  obtain ⟨hh,he⟩ := h.face_repeat hs hr (Ne.symm hi) hx hf.symm
  exact ⟨hh.symm,he⟩

end A211384Rounding
#print axioms A211384Rounding.Face.symm
#print axioms A211384Rounding.Peak.face_repeat
#print axioms A211384Rounding.Peak.face_repeat_right
