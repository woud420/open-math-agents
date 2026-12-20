import A211384Track22FiniteSpanGroupBinary

/-!
# Isolating the leading binary quotient
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem Prior.span_break_full  (h : Prior n) (hp : IsPrime p) (hb : SpanRoom p b)
    (hs : SpanBreak b (d::l)) (ho : (d::l).Pairwise (· > ·)) (hd : 1<d) (hn : d<n)
    (hl : ∀ i∈l, 1< i)
    (hf : ∀ front : List Nat, front.length≤2 → front ⊆ l → front.Pairwise (· > ·) →
      ∀ u, 1<u → u≤d → (∀ i∈front, u≤ i) → Q p d*(fee p front*a u)≤k) :
    fee p (d::l)*a 2≤k := by
  obtain ⟨front,tail,u,rfl,ha,hu,hd',hi,hj,hb'⟩ := span_break_split hs ho
  have h₁ := List.pairwise_append.mp (List.pairwise_cons.mp ho).2
  have h₂ : 1<u := by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hd
    exact hl u (List.mem_append.mpr (.inl hu))
  have h₃ := h.span_group_bound hp hb hb' h₁.2.1 h₂ (by omega)
    (fun i hh=>⟨hl i (List.mem_append.mpr (.inr hh)),hj _ hh⟩)
  rw [fee_cons,Nat.mul_assoc,span_fee_append,Nat.mul_assoc (fee ..)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃)) (hf front ha
    (fun _ he=>List.mem_append.mpr (.inl he)) h₁.1 u h₂ hd' hi)


theorem Prior.span_group_binary_front (h : Prior n) (hx : 0<x) (hn : x<n)
    (hp : IsPrime p) (hl : 11≤p) (hi : x=p*d) (ht : 1<d)
    (hm : l.length≤2) (ho : (d::l).Pairwise (· > ·)) (hs : SpanFourSet x x l)
    (hu : u≤d) (hv : ∀ i∈l, u≤ i) :
    Q 2 d*(fee 2 l*a u)≤a (x-1) := by
  have h₀ := Nat.mul_le_mul_right d hl
  cases l with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hu))
      (by rw [quot];exact term_mono (by omega))
  | cons i l =>
    have hh := hv i (.head _)
    have h₁ := (List.pairwise_cons.mp ho).1 i (.head _)
    obtain ⟨r,fr,_,er⟩ := hs i (.head _)
    cases l with
    | nil =>
      have h₂ := h.scale twoPrime ht (by decide : 0<3) (.inr (by decide)) (by omega)
      have h₃ := Nat.mul_le_mul_left (Q 2 i) (term_mono hh)
      rw [quot] at h₃
      rw [fee_cons,fee_nil,Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul h₂ (Nat.le_trans h₃ (term_mono (by omega : 2*i≤3*d))))
        (by rw [quot];exact term_mono (by omega))
    | cons j l =>
      have h₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 j (.head _)
      obtain ⟨s,fs,_,es⟩ := hs j (.tail _ (.head _))
      have h₃ := hv j (.tail _ (.head _))
      have h₄ : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hm;omega)
      rw [h₄,fee_cons,fee_cons,fee_nil,Nat.mul_one,←Nat.mul_assoc,←Nat.mul_assoc]
      exact h.span_group_three hx hn hp fr.prime fs.prime hl (span_remove_lt hx hi er h₁)
        (span_remove_lt hx er es h₂) hi er es h₃

end A211384Rounding
#print axioms A211384Rounding.Prior.span_break_full
#print axioms A211384Rounding.Prior.span_group_binary_front
