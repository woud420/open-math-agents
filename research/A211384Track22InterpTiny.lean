import A211384Track22InterpTinyLower
import A211384Track22FaceCase

/-!
# A pointwise bound for every binary peak with an even two-prime base
-/
namespace A211384Rounding

variable {s x q : Nat}

theorem Peak.interp_tiny_options (h : Peak 2 q (2*(s*x))) (hs : IsPrime s)
    (hl : 2<s) (hx : 1<x) (ht : ¬ThreeDistinct (2*(s*x)))
    (ha : a (2*(s*x))=modulus (2*(s*x)))
    (hb : a (2*(2*(s*x)))=modulus (2*(2*(s*x))))
    (hc : a (q*(2*(s*x)))=modulus (q*(2*(s*x)))) :
    Q 2 (q*(2*x))=Q 2 (2*(s*x)) ∧
      (q≤s → (a (2*(s*x))≤Q 2 (q*(2*(s*x)))*a (2*(s*x)-1) ∨
        3*q<2*s ∧ s<2*q ∧ a (2*(s*x))≤Q 2 (2*(s*x))*a (2*(s*x)-1))) := by
  have hp := h.pair.right
  have hq := hp.large
  have ho := h.pair.odd
  have hg := odd_prime_not_even hp (by omega)
  have hf := h.face_case twoPrime hs hl hx ht ha hb hc
  have hz := Nat.mul_le_mul_right x hl
  have hn := lt_index hq (by omega : 0<2*(2*(s*x)))
  rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q] at hn
  have hn' := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q)
    (by omega : 0<2*(s*x)))
  rw [←Nat.mul_assoc 2 q] at hn'
  have h₁ := (hf.base.tie h.before twoPrime hs (by omega) hx (by omega)).2.2.1
  have h₂ := (hf.second.tie h.before twoPrime hs (by omega)
    (Nat.lt_trans hx (lt_index hq (by omega))) (by
      rw [Nat.mul_left_comm s q,Nat.mul_left_comm 2 q];omega)).2.2.1
  have h₃ := (hf.first.tie h.before twoPrime hs (by omega) (by omega) (by
    rw [Nat.mul_left_comm s 2];omega)).2.2.1
  have hh := h
  rw [Nat.mul_left_comm 2 s] at hh
  have hu := hh.chain hs (by omega) (by omega)
  have ht' : Q 2 (q*(2*x))=Q 2 (2*(s*x)) := by rw [Nat.mul_left_comm 2 s];omega
  refine ⟨ht',fun hv=>?_⟩
  by_cases he : q=s ∨ 2*q<s ∨ q<s ∧ 2*s≤3*q
  · exact .inl (h.before.interp_tiny_lower (by omega) hv hg hx h₁ h₂ he)
  have hs' := odd_prime_not_even hs hl
  have hi := Nat.mul_lt_mul_of_pos_right (by omega : q<s) (by omega : 0<x)
  have hj := Nat.mul_lt_mul_of_pos_right (by omega : s<2*q) (by omega : 0<x)
  rw [Nat.mul_assoc 2 q] at hj
  refine .inr ⟨by omega,by omega,?_⟩
  rw [←ht']
  have h₄ : q*(2*x)≤2*(s*x)-1 := by rw [Nat.mul_left_comm];omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (term_mono h₄))
  rw [quot,Nat.mul_left_comm q 2]
  exact term_mono (by omega)

theorem Peak.interp_tiny (h : Peak 2 q (2*(s*x))) (hw : Widest 2 q (2*(s*x)))
    (hs : IsPrime s) (hl : 2<s) (hx : 1<x) (ht : ¬ThreeDistinct (2*(s*x)))
    (ha : a (2*(s*x))=modulus (2*(s*x)))
    (hb : a (2*(2*(s*x)))=modulus (2*(2*(s*x))))
    (hc : a (q*(2*(s*x)))=modulus (q*(2*(s*x)))) :
    a (2*(s*x))≤Q 2 (2*(s*x))*a (2*(s*x)-1) := by
  obtain ⟨he,hf⟩ := h.interp_tiny_options hs hl hx ht ha hb hc
  have hv : q≤s := by
    apply Nat.le_of_not_lt
    intro hi
    rw [Nat.mul_left_comm 2 s] at h hw he
    exact Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (hw.strict h hs (by omega) (by omega) hi)
  rcases hf hv with hu|hu
  · exact Nat.le_trans hu (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss))
  exact hu.2.2

end A211384Rounding
#print axioms A211384Rounding.Peak.interp_tiny_options
#print axioms A211384Rounding.Peak.interp_tiny
