import A211384Track22FiniteSpanGroupPrimes

/-!
# Separating at most two leading entries from the rest
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem span_break_split (hb : SpanBreak b (d::l)) (ho : (d::l).Pairwise (· > ·)) :
    ∃ front tail : List Nat, ∃ u, l=front++tail ∧ front.length≤2 ∧ u∈d::front ∧
      u≤d ∧ (∀ i∈front, u≤ i) ∧ (∀ i∈tail, b*i≤u) ∧ SpanBreak b tail := by
  obtain h|⟨front,tail,u,he,hl,hu,hf,ht,hb'⟩ := span_group_split hb ho
  · contradiction
  cases front with
  | nil => simp at hu
  | cons e front =>
    rw [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rw [List.length_cons] at hl
    exact ⟨front,tail,u,rfl,by omega,hu,hf _ (.head _),fun _ hi=>hf _ (.tail _ hi),ht,hb'⟩

theorem Prior.span_break_front (h : Prior n) (hp : IsPrime p) (hb : SpanRoom p b)
    (hs : SpanBreak b (d::l)) (ho : (d::l).Pairwise (· > ·)) (hd : 1<d) (hn : d<n)
    (hl : ∀ i∈l, 1< i)
    (hf : ∀ front : List Nat, front.length≤2 → front ⊆ l → front.Pairwise (· > ·) →
      ∀ u, 1<u → u≤d → (∀ i∈front, u≤ i) → fee p front*a u≤k) :
    fee p l*a 2≤k := by
  obtain ⟨front,tail,u,rfl,ha,hu,hd',hi,hj,hb'⟩ := span_break_split hs ho
  have h₁ := List.pairwise_append.mp (List.pairwise_cons.mp ho).2
  have h₂ : 1<u := by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hd
    exact hl u (List.mem_append.mpr (.inl hu))
  have h₃ := h.span_group_bound hp hb hb' h₁.2.1 h₂ (by omega)
    (fun i hh=>⟨hl i (List.mem_append.mpr (.inr hh)),hj _ hh⟩)
  rw [span_fee_append,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₃) (hf front ha
    (fun _ he=>List.mem_append.mpr (.inl he)) h₁.1 u h₂ hd' hi)

end A211384Rounding
#print axioms A211384Rounding.span_break_split
#print axioms A211384Rounding.Prior.span_break_front
