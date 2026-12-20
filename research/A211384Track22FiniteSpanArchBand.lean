import A211384Track22FiniteSpanArchDebt

/-!
# A distant pair controls every lower cluster of relative width at most seven fifths
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {l : Finset Nat}

theorem SpanFall.arch_band (h : SpanFall q z) (hq : 24*B^2≤q)
    (hl : ∀ d∈l, SpanGridPoint z B d ∧ SpanPoint z d ∧ u≤d ∧ d≤v)
    (hu : 50*z≤q*u) (hv : u≤v) (hw : 5*v≤7*u)
    (ha : SpanPoint z i) (hb : SpanPoint z j)
    (hy : j≤2*i) (ht : 3*(i+u)≤2*j) :
    a (z-1)^(l.card+1)<6^(l.card+1)*Q 2 z := by
  have hz := h.2.1
  have hq' : 0<q := by have := h.1.pair.right.large;omega
  have h₀ := Nat.mul_le_mul_left q hv
  have h₁ := Nat.mul_le_mul_left q hw
  rw [Nat.mul_left_comm q 5,Nat.mul_left_comm q 7] at h₁
  have h₂ := Nat.mul_le_mul_left q ht
  rw [Nat.mul_left_comm q 3,Nat.mul_add,Nat.mul_left_comm q 2] at h₂
  let c := q*u-2*z
  have hc : 1<c := by unfold c;omega
  have h₃ : SpanArchRow (z-1) (Q 2 z) c (q*v) (l.image (q*·)) := by
    constructor
    · intro f hf
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨_,ha,hb,hh⟩ := hl _ hd
      have := Nat.mul_le_mul_left q hb
      exact ⟨by unfold c;omega,Nat.mul_le_mul_left _ hh,h.low ha⟩
    intro f hf g hg hh
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
    have := (hl d hd).1.separate (hl e he).1 hq (Nat.lt_of_mul_lt_mul_left hh)
    omega
  obtain ⟨m,hm,hm',hm''⟩ := ceil_mul (by omega : 0<c) (Nat.mul_pos hq' ha.1)
  have h₄ := h.arch_many hc (by unfold c;omega) h₃ (by unfold c;omega) ha hb hy hm hm'
    (by unfold c at *;omega)
  rwa [Finset.card_image_of_injective _ (fun _ _ he=>Nat.mul_left_cancel hq' he)] at h₄

end A211384Rounding
#print axioms A211384Rounding.SpanFall.arch_band
