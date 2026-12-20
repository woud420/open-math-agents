import A211384Track22FiniteSpanWindowPreEven

/-!
# Pricing the leading odd deletions two at a time
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem Prior.span_pre_odd_front (h : Prior n) (hp : IsPrime p) (hh : 11≤p)
    (hn : 210*x≤n) (hd : p*y<105*x)
    (hb : SpanTailPay x v b) (hm : l.length≤3) (ho : l.Pairwise (· > ·))
    (hl : ∀ i∈l, 300≤ i ∧ p*i<y)
    (hu : u≤y) (hw : ∀ i∈l, u≤ i) :
    48*b*(fee p l*a u)≤a (105*x-3)*a (28*x) := by
  have h₀ := Nat.mul_le_mul_right y hh
  have h₁ : 48*b≤a (28*x) := by
    have hx' : 0<x := by omega
    have h₂ := hb.upper 1 15 (by decide) (by decide) (by omega) (by omega)
    rwa [show Q 1 15=1 by decide,Nat.mul_one] at h₂
  cases l with
  | nil =>
    rw [fee_nil,Nat.one_mul,Nat.mul_comm]
    exact Nat.mul_le_mul (term_mono (by omega)) h₁
  | cons i l =>
    obtain ⟨hi,hi'⟩ := hl i (.head _)
    rw [fee_cons,Nat.mul_assoc (Q ..)]
    cases l with
    | nil =>
      rw [fee_nil,Nat.one_mul,Nat.mul_comm]
      apply Nat.mul_le_mul _ h₁
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (hw i (.head _))))
        (by rw [quot];exact term_mono (by omega))
    | cons j l =>
      have hj := (List.pairwise_cons.mp ho).1 j (.head _)
      have h₂ := Nat.mul_le_mul_left p (show p*i+1≤y from hi')
      rw [Nat.mul_add,Nat.mul_one] at h₂
      have h₃ := h.scale hp (by omega : 1< i) (by omega : 0<p) (.inl (by omega)) (by omega)
      have h₄ := Nat.mul_le_mul_left (Q p j) (term_mono (hw j (.tail _ (.head _))))
      rw [quot] at h₄
      have h₅ := Nat.le_trans h₄ (term_mono (Nat.mul_le_mul_left p hj.le))
      have h₆ := Nat.le_trans (Nat.mul_le_mul h₃ h₅)
        (by rw [quot];exact term_mono (by omega) : Q p (p*i)*a (p*i)≤a (105*x-3))
      rw [fee_cons]
      cases l with
      | nil =>
        rw [fee_nil,Nat.mul_one,Nat.mul_comm (48*b)]
        exact Nat.mul_le_mul h₆ h₁
      | cons k l =>
        obtain ⟨hk,hk'⟩ := hl k (.tail _ (.tail _ (.head _)))
        have h₇ := hb.upper p k (by omega) (by omega)
          (Nat.le_trans (Nat.mul_le_mul_left p hk'.le) hd.le) (by omega)
        have h₈ : l=[] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hm;omega)
        rw [h₈,fee_cons,fee_nil,Nat.mul_one]
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul h₆ h₇)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_pre_odd_front
