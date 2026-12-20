import A211384Track22FiniteSpanArchBand
import A211384Track22FiniteSpanGridLocal

/-!
# A bound for clusters of larger odd divisors in the presence of two smaller odd divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {e : Finset Nat}

theorem span_arch_threshold (hr : 0<r) (hs : 0<s) (hrs : 3*r<2*s) (hs' : s≤2*r)
    (ht : 3*(r*s)≤t)
    (hi : s*i=z) (hj : r*j=z) (hu : t*u=z) :
    j≤2*i ∧ 3*(i+u)≤2*j := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hr
    rw [hj,Nat.mul_left_comm,←Nat.mul_assoc,←hi]
    exact Nat.mul_le_mul_right _ hs'
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hr hs)
  have h₀ := Nat.mul_le_mul_right z hrs
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc] at h₀
  have h₁ := Nat.mul_le_mul_right u ht
  rw [Nat.mul_assoc,hu] at h₁
  rw [Nat.mul_left_comm (r*s) 3,Nat.mul_add,Nat.mul_assoc r,hi,
    Nat.mul_left_comm (r*s) 2,Nat.mul_comm r s,Nat.mul_assoc s r j,hj]
  rw [Nat.mul_comm r s] at h₁
  omega

theorem SpanFall.arch_outer (h : SpanFall q z) (hq : 24*B^2≤q)
    (hr : SpanOddDiv z r) (hs : SpanOddDiv z s) (hrs : 3*r<2*s) (hs' : s≤2*r)
    (he : ∀ d∈e, SpanOddDiv z d ∧ 3*(r*s)≤d ∧ d≤B)
    (hl : ∀ d∈e,∀ f∈e,5*d≤7*f) (hne : e.Nonempty) :
    a (z-1)^(e.card+1)<6^(e.card+1)*Q 2 z := by
  have hz := h.2.1
  have hr' := hr.1
  have hs'' := hs.1
  let t := e.max' hne
  let p := e.min' hne
  have ht : t∈e := e.max'_mem _
  have hp : p∈e := e.min'_mem _
  obtain ⟨ht₀,ht₁,ht₂⟩ := he _ ht
  obtain ⟨hp₀,_,_⟩ := he _ hp
  have h₀ := Nat.mul_div_cancel' ht₀.2.2
  have h₁ := Nat.mul_div_cancel' hp₀.2.2
  have h₂ : 50*z≤q*(z/t) := by
    have h₃ := Nat.mul_le_mul (by omega : 2≤r) (by omega : 2≤s)
    have h₄ := Nat.mul_le_mul_left B (by omega : 3≤B)
    rw [Nat.mul_comm B 3,←Nat.pow_two] at h₄
    exact Nat.le_trans (by rw [Nat.mul_assoc,h₀] : 50*z≤50*t*(z/t))
      (Nat.mul_le_mul_right _ (by omega))
  have h₃ : z/t≤z/p := Nat.div_le_div_left (Finset.le_max' _ _ hp) (by have := hp₀.1;omega)
  have h₄ : 5*(z/p)≤7*(z/t) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<t by have := ht₀.1;omega)
      (show 0<p by have := hp₀.1;omega))
    rw [Nat.mul_left_comm (t*p) 5,Nat.mul_assoc t,h₁,
      Nat.mul_left_comm (t*p) 7,Nat.mul_comm t p,Nat.mul_assoc p,h₀,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hl t ht p hp)
  have h₅ := span_arch_threshold (by omega) (by omega) hrs hs' ht₁
    (Nat.mul_div_cancel' hs.2.2) (Nat.mul_div_cancel' hr.2.2) h₀
  let f := fun d=>z/d
  have hl' : ∀ d∈e.image f, SpanGridPoint z B d ∧ SpanPoint z d ∧ z/t≤d ∧ d≤z/p := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hd',_,hd''⟩ := he d hd
    have := hd'.1
    exact ⟨⟨d,by omega,by omega,.inl (Nat.mul_div_cancel' hd'.2.2)⟩,hd'.point (by omega),
      Nat.div_le_div_left (Finset.le_max' _ _ hd) (by omega),
      Nat.div_le_div_left (Finset.min'_le _ _ hd) (by have := hp₀.1;omega)⟩
  have hi : Set.InjOn f e := by
    intro a ha b hb hf
    unfold f at hf
    exact Nat.mul_right_cancel ((he b hb).1.point (by omega)).1
      (by rw [←hf,Nat.mul_div_cancel' (he a ha).1.2.2,hf,Nat.mul_div_cancel' (he b hb).1.2.2])
  have hu := h.arch_band hq hl' h₂ h₃ h₄ (hs.point (by omega)) (hr.point (by omega)) h₅.1 h₅.2
  rwa [Finset.card_image_of_injOn hi] at hu

end A211384Rounding
#print axioms A211384Rounding.span_arch_threshold
#print axioms A211384Rounding.SpanFall.arch_outer
