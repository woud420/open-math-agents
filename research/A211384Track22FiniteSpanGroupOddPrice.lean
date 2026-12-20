import A211384Track22FiniteSpanGroupOddLeast

/-!
# The first two odd deletions use at most a square of the least prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem Prior.span_least_front (h : Prior n) (hp : IsPrime p) (hh : 2<p)
    (hv : 1<v) (hn : p*v≤n)
    (hm : l.length≤2) (ho : l.Pairwise (· > ·))
    (hl : ∀ i∈l, 1< i ∧ p*i<v)
    (hu : u≤v) (hw : ∀ i∈l, u≤ i) :
    fee p l*a u≤a (p*v-1) := by
  have h₀ := Nat.mul_le_mul_right v (by omega : 3≤p)
  cases l with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact term_mono (by omega)
  | cons i l =>
    obtain ⟨hi,hi'⟩ := hl i (.head _)
    rw [fee_cons,Nat.mul_assoc]
    cases l with
    | nil =>
      rw [fee_nil,Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (hw i (.head _))))
        (by rw [quot];exact term_mono (by omega))
    | cons j l =>
      have hj := (List.pairwise_cons.mp ho).1 j (.head _)
      have h₁ := Nat.mul_lt_mul_of_pos_left hi' (by omega : 0<p)
      have h₂ := h.scale hp hi (by omega : 0<p) (.inl (by omega)) (by omega)
      have h₃ := Nat.mul_le_mul_left (Q p j) (term_mono (hw j (.tail _ (.head _))))
      rw [quot] at h₃
      have h₄ := Nat.le_trans h₃ (term_mono (Nat.mul_le_mul_left p hj.le))
      have h₅ : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hm;omega)
      rw [h₅,fee_cons,fee_nil,Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul h₂ h₄) (by rw [quot];exact term_mono (by omega))

theorem Prior.span_least_high (h : Prior n) (hp : IsPrime p) (hh : 2<p)
    (hv : 0<v) (hn : p*v≤n) (he : SpanAbove (p*v) p) (ho : ¬2∣p*v)
    (hc : SmallFour (p*v)) (ha : a (p*v)=modulus (p*v))
    (ht : ¬SpanFourDense (p^3) (p*v)) :
    a (p*v)*a 2≤a (p*v-1)^2 := by
  have h₀ := Nat.mul_le_mul_right v (by omega : 3≤p)
  obtain ⟨hv',hc'⟩ := small_four_not_prime hp hv hc
  obtain ⟨l,hl,hl'⟩ := span_removals (p:=p) hv
  obtain ⟨ho',hs⟩ := span_odd_least_extend (fun _ hi=>(hl' _).mp hi) hp hh he ho hv' hc' hl ht
  have h₁ : ∀ i∈l, 1< i ∧ p*i<v := by
    intro i hi
    obtain ⟨_,_,_,_,ha⟩ := span_odd_remove he ho hv' hc' ((hl' _).mp hi)
    exact ha
  have h₂ := h.span_break_front hp (.inr ⟨by omega, Nat.le_refl _⟩) hs ho' (by omega)
    (by omega) (fun _ hi=>(h₁ _ hi).1) (by
      intro front hm hw hy u _ hu hi
      exact h.span_least_front hp hh hv' hn hm hy (fun _ hh=>h₁ _ (hw hh)) hu hi)
  have h₃ := deletion_bound hp hv hl' (by rw [Nat.one_mul];exact Nat.le_of_eq ha :
    a (p*v)≤1*modulus (p*v))
  rw [Nat.one_mul] at h₃
  rw [←quot p v,Nat.mul_right_comm,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_right _ h₃) h₂)
    (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_least_front
#print axioms A211384Rounding.Prior.span_least_high
