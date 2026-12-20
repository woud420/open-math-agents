import A211384Track22FiniteSpanWindowSkip

/-!
# At most three leading terms suffice after a uniform four-point exclusion
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem SpanSkip.split (h : SpanSkip (((b+1)*p)^3) (d::l))
    (ho : (d::l).Pairwise (· > ·)) :
    ∃ front tail : List Nat, ∃ u, l=front++tail ∧ front.length≤2 ∧ u∈d::front ∧
      u≤d ∧ (∀ i∈front, u≤ i) ∧ p*(b*spanCharge p tail)≤u := by
  by_cases he : p*(b*spanCharge p l)≤d
  · exact ⟨[],l,d,rfl,by simp,.head _,by simp,by simp,he⟩
  cases l with
  | nil => simp [spanCharge] at he
  | cons i l =>
    have hi := List.pairwise_cons.mp ho
    have h₁ := hi.1 i (.head _)
    by_cases hf : p*(b*spanCharge p l)≤ i
    · exact ⟨[i],l,i,rfl,by simp,.tail _ (.head _),h₁.le,by simp,hf⟩
    cases l with
    | nil => simp [spanCharge] at hf
    | cons j l =>
      have h₂ := (List.pairwise_cons.mp hi.2).1 j (.head _)
      exact ⟨[i,j],l,j,rfl,by simp,.tail _ (.tail _ (.head _)),by omega,
        by simp;omega,((h.front ho).resolve_left he).resolve_left hf⟩

theorem Prior.span_window_full (h : Prior n) (hp : IsPrime p)
    (hb : p=2 ∧ b=2 ∨ p≠2 ∧ b=1)
    (hs : SpanSkip (((b+1)*p)^3) (d::l)) (ho : (d::l).Pairwise (· > ·))
    (hd : 1<d) (hn : d<n) (hl : ∀ i∈l, 1< i)
    (hf : ∀ front : List Nat, front.length≤2 → front ⊆ l → front.Pairwise (· > ·) →
      ∀ u, 1<u → u≤d → (∀ i∈front, u≤ i) → m*(fee p front*a u)≤k) :
    m*(fee p l*a 2)≤k := by
  obtain ⟨front,tail,u,rfl,ha,hu,hd',hi,hj⟩ := hs.split ho
  have h₁ := List.pairwise_append.mp (List.pairwise_cons.mp ho).2
  have h₂ : 1<u := by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hd
    exact hl u (List.mem_append.mpr (.inl hu))
  have h₃ := h.span_charge_list hp hb (fun _ hh=>hl _ (List.mem_append.mpr (.inr hh)))
    h₂ (by omega) hj
  rw [span_fee_append,Nat.mul_assoc (fee ..)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃)) (hf front ha
    (fun _ he=>List.mem_append.mpr (.inl he)) h₁.1 u h₂ hd' hi)

end A211384Rounding
#print axioms A211384Rounding.SpanSkip.split
#print axioms A211384Rounding.Prior.span_window_full
