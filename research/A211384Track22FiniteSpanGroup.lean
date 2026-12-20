import A211384Track22FiniteSpanSparseThirdPeak

/-!
# Price of any three successive quotients above a fixed lower endpoint
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanRoom (p b : Nat) := (p=2 ∧ 14≤b) ∨ (p≠2 ∧ p^3≤b)

theorem Prior.span_group (h : Prior n) {b : Nat} (hp : IsPrime p)
    (hb : SpanRoom p b) (hl : l.Pairwise (· > ·)) (ht : l.length≤3)
    (hx : 1<x) (hy : x≤y) (hn : y<n)
    (hd : ∀ d∈l, x≤d ∧ b*d≤y) :
    fee p l*a x ≤ a y := by
  have hr : fee p l = fee p l.reverse := by rw [fee,fee,List.map_reverse,List.prod_reverse]
  rw [hr]
  have ho := List.pairwise_reverse.mpr (show List.Pairwise (fun u v=>v<u) l from hl)
  have hd' : ∀ d∈l.reverse, x≤d := fun _ hh=>(hd _ (List.mem_reverse.mp hh)).1
  rcases hb with ⟨rfl,hb⟩|⟨he,hb⟩
  · have hs : ∀ d∈l.reverse, 2*(2^(0+l.reverse.length)-1)*d≤y := by
      intro d hh
      apply Nat.le_trans _ (hd _ (List.mem_reverse.mp hh)).2
      apply Nat.mul_le_mul_right
      rw [List.length_reverse,Nat.zero_add]
      have h₁ := Nat.pow_le_pow_right (by decide : 0<2) ht
      omega
    rcases h.grid_collect ho hx hd' hn hs with hm|hm
    · rwa [show gridStep 0=1 by decide,Nat.one_mul] at hm
    rw [hm,fee_nil,Nat.one_mul]
    exact term_mono hy
  have hs : ∀ d∈l.reverse, p^l.reverse.length*(1*d)≤y := by
    intro d hh
    rw [Nat.one_mul,List.length_reverse]
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.pow_le_pow_right (by have := hp.large;omega : 0<p) ht) hb))
        (hd _ (List.mem_reverse.mp hh)).2
  rcases h.grid_odd hp he ho hx (by decide : 0<1) hd' hn hs with hm|hm
  · rwa [Nat.one_mul] at hm
  rw [hm,fee_nil,Nat.one_mul]
  exact term_mono hy

def SpanBreak (b : Nat) (l : List Nat) :=
  ∀ d∈l, ∀ i∈l, ∀ j∈l, ∀ k∈l, i<d → j< i → k<j →
    b*i≤d ∨ b*j≤ i ∨ b*k≤j

theorem SpanBreak.tail {b : Nat} (hs : SpanBreak b (d::l)) : SpanBreak b l :=
  fun i hi j hj k hk m hm=>hs i (.tail _ hi) j (.tail _ hj) k (.tail _ hk) m (.tail _ hm)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_group
#print axioms A211384Rounding.SpanBreak.tail
