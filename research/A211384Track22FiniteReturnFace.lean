import A211384Track22FiniteReturnJump
import A211384Track22HalvingPair

/-!
# Exclude jumps by a factor at most eight on two-prime bases at bounded directions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The two tied directions control the whole quotient of any no-larger prime. -/
theorem FaceCase.return_small (f : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (ht : q≤r) :
    Q q (r*(s*x))*a (q*x)≤a (r*(s*x)-1) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hr := f.left.large
  have hs := f.right.large
  have hi := f.lt
  have hx := f.positive
  have hz := h.base
  have hn := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<r*(s*x)))
  rw [←Nat.mul_assoc p q] at hn
  have he := (f.second.tie h.before f.left f.right (by omega)
    (Nat.lt_trans hx (lt_index hq (by omega)))
    (by rwa [Nat.mul_left_comm s q,Nat.mul_left_comm r q])).2.2.1
  have h₁ := Nat.mul_lt_mul_of_pos_right (by omega : q<s)
    (Nat.mul_pos (by omega : 0<r) (by omega : 0<x))
  rw [Nat.mul_left_comm s r x] at h₁
  apply Nat.le_of_mul_le_mul_right _ (A211384Rounding.positive (by omega : 0<r*(s*x)))
  rw [Nat.mul_right_comm,quot,Nat.mul_left_comm q r,Nat.mul_left_comm q s,face_product he,
    Nat.mul_left_comm r q,Nat.mul_left_comm s q]
  exact Nat.mul_le_mul (term_mono (by omega)) (term_mono (Nat.mul_le_mul_right _ ht))

theorem Peak.return_face (h : Peak p q (r*(s*x))) (hr : IsPrime r) (ht : IsPrime s)
    (hi : r<s) (hx : 1<x) (hz : 27≤r*(s*x)) (hc : ¬ThreeDistinct (r*(s*x)))
    (hs : (test p q (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hf : (test p q (r*(s*x))).fits (a (r*(s*x)-1)+2))
    (hp : p≤q) (hq : q≤r) (hu : a (p*q)≤Q p (r*(s*x))) :
    8*a (r*(s*x)-1)<a (r*(s*x)) := by
  obtain ⟨ha,hb,hd⟩ := h.step_resets (by omega) (by omega) hs hf
  have f := h.face_case hr ht hi hx hc ha hb hd
  have hh := f.return_small h hq
  have h₁ := Nat.lt_trans hx (lt_index h.pair.right.large (by omega))
  have hl := above h₁
  exact h.return_pair hz hs hf hp hu
    (by rw [Nat.mul_comm];exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hh)

theorem return_face_uniform (b : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → q≤b → w≤z → ¬ThreeDistinct z →
      (∀ r, Nat.Prime r → r∣z → q≤r) →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      8*a (z-1)<a z := by
  obtain ⟨v,hv⟩ := uniform_quotients (a (b*b))
  refine ⟨v+27,?_⟩
  intro p q z h hp hq hz hc hr hs hf
  have ht := h.pair.left.large
  have hu := h.pair.right.large
  have hi := Nat.mul_le_mul_right z (Nat.mul_le_mul ht hu)
  have hk := hv _ _ _ h.before ht (by omega : v≤z) (by omega)
  have hj := Nat.le_trans (term_mono (Nat.mul_le_mul (by omega : p≤b) hq)) hk.le
  obtain ⟨r,s,x,hl,hn,he,hx,rfl,_⟩ := h.step_nopair (by omega) (by omega) hs hf hc
  exact h.return_face hl hn he hx (by omega) hc hs hf hp
    (hr r (prime_iff.mp hl) (Nat.dvd_mul_right ..)) hj

end A211384Rounding
#print axioms A211384Rounding.FaceCase.return_small
#print axioms A211384Rounding.Peak.return_face
#print axioms A211384Rounding.return_face_uniform
