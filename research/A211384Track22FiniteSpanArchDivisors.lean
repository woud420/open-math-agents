import A211384Track22FiniteSpanArchCopy

/-!
# A small rescalable divisor cluster requires twice as many layers
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {e l : Finset Nat}

theorem SpanFall.arch_divisors (h : SpanFall q z) (hq : 24*B^2≤q)
    (hl : ∀ d∈e, SpanOddDiv z d ∧ SpanOddDiv z (t*d) ∧ t*d≤B ∧ r≤d ∧ d≤s)
    (hr : r∈e) (hs : s∈e) (hrs : r<s) (ht : 0<t) (hw : 5*s≤7*r)
    (ha : SpanOddDiv z p) (hb : s≤2*p)
    (hj : 3*p*(t*s+r)≤2*r*(t*s)) :
    a (z-1)^(2*e.card-1)<6^(2*e.card-1)*Q 2 z := by
  have hz := h.2.1
  let f := fun d=>z/d
  have hu (d : Nat) (hd : SpanOddDiv z d) : d*f d=z := Nat.mul_div_cancel' hd.2.2
  have hv (d : Nat) (hd : SpanOddDiv z d) : 0<f d := (hd.point (by omega)).1
  have hu' (d : Nat) (hd : d∈e) : f d=t*f (t*d) := by
    have h₀ := hl _ hd
    exact Nat.mul_left_cancel (by have := h₀.1.1;omega : 0<d)
      (by rw [Nat.mul_left_comm d t,←Nat.mul_assoc,hu _ h₀.2.1,hu _ h₀.1])
  have h₀ := (hl _ hr).1
  have h₁ := (hl _ hs).1
  have hr' := h₀.1
  have hp' := ha.1
  have h₂ : f s<f r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hrs (hv _ h₁))
      ((hu _ h₁).trans (hu _ h₀).symm)
  have h₃ : 5*f r≤7*f s := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<s) (by omega : 0<r))
    rw [Nat.mul_left_comm (s*r) 5,Nat.mul_assoc s,hu _ h₀,
      Nat.mul_left_comm (s*r) 7,Nat.mul_comm s r,Nat.mul_assoc r,hu _ h₁,
      ←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hw
  have h₄ : f p≤2*f s := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<p)
    rw [hu _ ha,Nat.mul_left_comm,←Nat.mul_assoc,←hu _ h₁]
    exact Nat.mul_le_mul_right _ hb
  have h₅ : 50*z≤q*f (t*s) := by
    have h₀ := (hl _ hs).2.2.1
    have h₁ := Nat.le_mul_of_pos_left s ht
    have h₂ := Nat.mul_le_mul_left B (by omega : 3≤B)
    rw [Nat.mul_comm B 3,←Nat.pow_two] at h₂
    exact Nat.le_trans (by rw [Nat.mul_assoc,hu _ (hl _ hs).2.1] : 50*z≤50*(t*s)*f (t*s))
      (Nat.mul_le_mul_right _ (by omega))
  have h₆ : 3*(f r+f (t*s))≤2*f p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by omega : 0<r)
      (Nat.mul_pos ht (by omega : 0<s))) (by omega : 0<p))
    have h₇ : r*(t*s)*p*(3*(f r+f (t*s)))=3*p*(t*s+r)*z := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add (3*p), Nat.add_mul]
      congr 1
      · rw [←hu _ h₀];ac_rfl
      · rw [←hu _ (hl _ hs).2.1];ac_rfl
    rw [h₇, show r*(t*s)*p*(2*f p)=2*r*(t*s)*z by rw [←hu _ ha];ac_rfl]
    exact Nat.mul_le_mul_right _ hj
  have hf : Set.InjOn f e := by
    intro d hd b hb he
    exact Nat.mul_right_cancel (hv _ (hl _ hb).1)
      (by rw [←he,hu _ (hl _ hd).1,he,hu _ (hl _ hb).1])
  have h₇ : ∀ d∈e.image f, SpanGridPoint z B d ∧ SpanPoint z d ∧ f s≤d ∧ d≤f r ∧
      ∃ c, SpanGridPoint z B c ∧ SpanPoint z c ∧ d=t*c := by
    intro d hd
    obtain ⟨u,hud,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha,hb,hc,hl,hh⟩ := hl u hud
    have h₈ := ha.1
    have h₉ := hb.1
    have h₁₀ := Nat.le_mul_of_pos_left u ht
    exact ⟨⟨u,by omega,by omega,.inl (hu _ ha)⟩,ha.point (by omega),
      Nat.div_le_div_left hh (by omega),Nat.div_le_div_left hl (by omega),
      _,⟨t*u,by omega,by omega,.inl (hu _ hb)⟩,hb.point (by omega),hu' _ hud⟩
  have h₈ := h.arch_copy hq h₇ (Finset.mem_image_of_mem f hs) (Finset.mem_image_of_mem f hr)
    h₂ h₅ ht (hu' _ hs) (hu' _ hr) h₃ (ha.point (by omega)) h₄ h₆
  rwa [Finset.card_image_of_injOn hf] at h₈

end A211384Rounding
#print axioms A211384Rounding.SpanFall.arch_divisors
