import A211384Track22FiniteSpanGridBlock

/-!
# Growth of prime factors in the absence of a fixed-size block
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l : List Nat}

def SpanBunch (z t k A : Nat) :=
  ∃ l : List Nat, l.Pairwise (· < ·) ∧ l.length=k ∧
    (∀ p∈l, Factor z p ∧ t<p) ∧ ∀ p∈l, ∀ r∈l, p≤A*r

theorem span_grid_sparse (ht : 0<t) (ho : l.Pairwise (· < ·))
    (hl : ∀ p∈l, Factor z p ∧ t<p) (ha : 0<B)
    (hs : ¬SpanBunch z t k B) (hm : m*k<l.length) :
    ∃ p∈l,B^m*t<p := by
  induction m generalizing l t with
  | zero =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil l (show l≠[] by intro he;simp [he] at hm)
    exact ⟨p,hp,by rw [Nat.pow_zero,Nat.one_mul];exact (hl p hp).2⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    have hh : (l.take k++l.drop k).Pairwise (· < ·) := by rwa [List.take_append_drop]
    obtain ⟨h₁,h₂,h₃⟩ := List.pairwise_append.mp hh
    have h₄ : ∀ p∈l.take k, Factor z p ∧ t<p :=
      fun p hp=>hl p (List.mem_of_mem_take hp)
    have h₅ : ¬(∀ p∈l.take k, ∀ r∈l.take k,p≤B*r) := by
      intro he
      exact hs ⟨l.take k,h₁,by rw [List.length_take];omega,h₄,he⟩
    push Not at h₅
    obtain ⟨p,hp,r,hr,h₆⟩ := h₅
    have h₇ : B*t<p := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (h₄ _ hr).2 ha) h₆
    have h₈ : ∀ u∈l.drop k,Factor z u ∧ B*t<u := by
      intro u hu
      exact ⟨(hl u (List.mem_of_mem_drop hu)).1,Nat.lt_trans h₇ (h₃ _ hp _ hu)⟩
    have h₉ : ¬SpanBunch z (B*t) k B := by
      rintro ⟨w,hw,he,hf,hg⟩
      exact hs ⟨w,hw,he,fun u hu=>⟨(hf _ hu).1,
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) (hf _ hu).2⟩,hg⟩
    obtain ⟨u,hu,h₁₀⟩ := ih (Nat.mul_pos ha ht) h₂ h₈ h₉ (by rw [List.length_drop];omega)
    exact ⟨u,List.mem_of_mem_drop hu,by rwa [Nat.pow_succ,Nat.mul_assoc]⟩

end A211384Rounding
#print axioms A211384Rounding.span_grid_sparse
