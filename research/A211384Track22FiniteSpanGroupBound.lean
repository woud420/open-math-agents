import A211384Track22FiniteSpanGroupSplit

/-!
# A bound for a product of quotients in separated groups of at most three
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem Prior.span_group_bound (h : Prior n) {b : Nat} (hp : IsPrime p)
    (hb : SpanRoom p b) (hs : SpanBreak b l)
    (ho : l.Pairwise (· > ·)) (hk : 1<k) (hn : k<n)
    (hd : ∀ d∈l, 1<d ∧ b*d≤k) :
    fee p l*a 2 ≤ a k := by
  suffices hh : ∀ m, l.length≤m → fee p l*a 2≤a k from hh _ (Nat.le_refl _)
  intro m hm
  induction m generalizing k l with
  | zero =>
    have : l=[] := List.length_eq_zero_iff.mp (by omega)
    rw [this,fee_nil,Nat.one_mul]
    exact term_mono hk
  | succ m ih =>
    rcases span_group_split hs ho with rfl|⟨l₁,l₂,x,rfl,h₁,h₂,h₃,h₄,h₅⟩
    · rw [fee_nil,Nat.one_mul]
      exact term_mono hk
    have h₆ : 0<b := by
      rcases hb with ⟨_,hb⟩|⟨_,hb⟩
      · omega
      exact Nat.lt_of_lt_of_le (Nat.pow_pos (by have := hp.large;omega : 0<p)) hb
    obtain ⟨hx,hx'⟩ := hd x (List.mem_append.mpr (.inl h₂))
    have h₇ := Nat.le_trans (Nat.le_mul_of_pos_left x h₆) hx'
    have h₈ := (List.pairwise_append.mp ho)
    have h₉ : 0<l₁.length := List.length_pos_of_mem h₂
    have h₁₀ := ih h₅ h₈.2.1 hx (by omega)
      (fun d hh=>⟨(hd _ (List.mem_append.mpr (.inr hh))).1,h₄ _ hh⟩)
      (by rw [List.length_append] at hm;omega)
    rw [span_fee_append,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₁₀)
      (h.span_group hp hb h₈.1 h₁ hx h₇ hn
        (fun d hh=>⟨h₃ _ hh,(hd _ (List.mem_append.mpr (.inl hh))).2⟩))

def SpanFourDense (b x : Nat) := ∃ p r s t,
  Factor x p ∧ Factor x r ∧ Factor x s ∧ Factor x t ∧
  2<p ∧ p<r ∧ r<s ∧ s<t ∧ r<b*p ∧ s<b*r ∧ t<b*s

theorem span_remove_gap {i j b : Nat} (hx : 0<x) (hi : x=p*i) (hj : x=r*j)
    (hh : ¬b*j≤ i) : r<b*p := by
  have hp := Nat.pos_of_mul_pos_right (by omega : 0<p*i)
  exact Nat.lt_of_not_ge (fun he=>hh (by
    have := span_room_le hp hi hj (by rwa [Nat.one_mul] : b*p≤1*r)
    omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_group_bound
#print axioms A211384Rounding.span_remove_gap
