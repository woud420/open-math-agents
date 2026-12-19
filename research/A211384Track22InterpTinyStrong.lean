import A211384Track22InterpTinyMiddle
import A211384Track22InterpTiny

/-!
# An upper bound by the quotient after the decrease at all even two-prime bases
-/
namespace A211384Rounding

variable {s x q : Nat}

theorem Prior.interp_tiny_middle_bound (h : Prior (2*q*(2*(s*x)))) (hq : 3≤q)
    (hl : 3*q<2*s) (hu : s<2*q) (hx : 1<x) (hb : q=3 → 5≤x)
    (ho : ¬2∣q) (hs : ¬2∣s) (ha : Q 2 (s*x)=Q 2 x)
    (he : Q 2 (s*(q*x))=Q 2 (q*x)) :
    a (2*(s*x))≤Q 2 (q*(2*(s*x)))*a (2*(s*x)-1) := by
  let m := (q+1)/2
  let d := 2*(s*x)-1
  have hm : 2*m=q+1 := by unfold m;omega
  have ht := Nat.mul_le_mul_right x (by omega : q≤s)
  have ht' := Nat.le_mul_of_pos_right q (by omega : 0<x)
  have hh : 2*(m*d)=2*(q*(s*x))+d-q := by
    rw [←Nat.mul_assoc,hm,Nat.succ_mul q d]
    unfold d
    rw [Nat.mul_sub q,Nat.mul_left_comm q 2,Nat.mul_one]
    have := Nat.le_mul_of_pos_right q (by omega : 0<s*x)
    omega
  have h₁ : q*(s*x)≤m*d := by unfold d at *;omega
  have h₂ : 3*(m*d)<2*q*(2*(s*x)) := by
    have := Nat.mul_le_mul_right (s*x) hq
    rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q 2]
    unfold d at *
    omega
  have h₃ := h.interp_tiny_middle hq hl hu hx hb ho hs ha
  have h₄ := Nat.le_trans (Nat.mul_le_mul h₃ (term_mono h₁))
    (h.product (by decide : 0<3) (by omega : 0<m) (by unfold d;omega : 1<d) (.inl (by decide)) h₂)
  have h₅ := Nat.le_trans h₄ (Nat.mul_le_mul_right _ (term_mono (Nat.le_of_lt h₂)))
  rw [Nat.mul_left_comm s q] at he
  rw [←he,Nat.mul_right_comm,quot,←Nat.mul_left_comm q 2 (s*x),
    Nat.mul_comm (a (q*_))] at h₅
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q)
    (by omega : 0<2*(s*x))))
  rw [Nat.mul_right_comm,quot,←Nat.mul_assoc 2 q]
  exact h₅

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tiny_short (hx : 1<x) (hl : x≤4) : a (2*(5*x))≤2*a (2*(5*x)-1) := by
  have h : ∀ i : Fin 5, 1<i.val → a (2*(5*i.val))≤2*a (2*(5*i.val)-1) := by decide +kernel
  exact h ⟨x,by omega⟩ hx

theorem Peak.interp_tiny_strong (h : Peak 2 q (2*(s*x))) (hw : Widest 2 q (2*(s*x)))
    (hs : IsPrime s) (hl : 2<s) (hx : 1<x) (ht : ¬ThreeDistinct (2*(s*x)))
    (ha : a (2*(s*x))=modulus (2*(s*x)))
    (hb : a (2*(2*(s*x)))=modulus (2*(2*(s*x))))
    (hc : a (q*(2*(s*x)))=modulus (q*(2*(s*x)))) :
    a (2*(s*x))≤Q 2 (q*(2*(s*x)))*a (2*(s*x)-1) := by
  obtain ⟨he,hf⟩ := h.interp_tiny_options hs hl hx ht ha hb hc
  have hv : q≤s := by
    apply Nat.le_of_not_lt
    intro hi
    rw [Nat.mul_left_comm 2 s] at h hw he
    exact Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (hw.strict h hs (by omega) (by omega) hi)
  rcases hf hv with hu|⟨hu,hu',_⟩
  · exact hu
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hq' := odd_prime_not_even h.pair.right (by omega)
  have hg := odd_prime_not_even hs hl
  have ht' := Nat.mul_le_mul_right x hl
  by_cases hk : q=3 → 5≤x
  · have k := h.face_case twoPrime hs hl hx ht ha hb hc
    have hn := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q)
      (by omega : 0<2*(s*x)))
    rw [←Nat.mul_assoc 2 q] at hn
    have hi := lt_index hq (by omega : 0<x)
    have hj := lt_index hq (by omega : 0<2*(s*x))
    have h₁ := (k.base.tie h.before twoPrime hs (by omega) hx (by omega)).2.2.1
    have h₂ := (k.second.tie h.before twoPrime hs (by omega) (by omega)
      (by rw [Nat.mul_left_comm s q,Nat.mul_left_comm 2 q];omega)).2.2.1
    exact h.before.interp_tiny_middle_bound (by omega) hu hu' hx hk hq' hg h₁ h₂
  have hs' : s=5 := by omega
  subst s
  apply Nat.le_trans (tiny_short hx (by omega))
  apply Nat.mul_le_mul_right
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q)
    (by omega : 0<2*(5*x))))
  rw [quot]
  exact joint_double (by have := Nat.le_mul_of_pos_left (2*(5*x)) (by omega : 0<q);omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_tiny_middle_bound
#print axioms A211384Rounding.tiny_short
#print axioms A211384Rounding.Peak.interp_tiny_strong
