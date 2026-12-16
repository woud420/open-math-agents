import A211384SuperTripleGrowth

/-!
# Large earlier decreases for every fixed pair, including two
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

theorem unbounded (hp : p.Prime) (hq : q.Prime) (ho : p<q)
    (hb : 0<B) (G : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(p*q*r)) ≤ G*M (p*q*r) →
      Large (2*(p*q*r)) ((r+2)/3) B := by
  let C := price p q G B
  obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two (C^4) 5 2 (by decide) (by decide))
  filter_upwards [growth p q C hb hp.pos hq.pos, eventually_ge_atTop (3*m+30)]
    with r hg h₀ hr ha
  let t := (r+2)/3
  have ht : 0<t := by unfold t; omega
  have ht' : t≤r ∧ r≤4*t ∧ m≤t ∧ 5*t≤2*r := by unfold t;omega
  have h := charge hp hq hr hb ha ht ht'.2.1
  have h₁ : C^4*W t B t < W t B r := wgap hb ht'.1 (hm t ht'.2.2.1 r ht'.2.2.2)
  specialize hg t
  by_contra he
  by_cases h₂ : p=2
  · subst p
    by_cases h₅ : q=5
    · subst q
      exact five (by omega) ht hb le_rfl he h h₁
    exact even hq ho h₅ ht'.1 ht hb he h hg
  exact odd hp hq (by have := hp.two_le;omega) ho ht'.1 ht hb he h hg

theorem drop (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hb : 0<B) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (p*q*r)=2 → 2 < Q 2 (p*q*r-1) →
      ∃ u v d, u.Prime ∧ v.Prime ∧ (u≠2 ∨ v≠2) ∧
        r≤3*d ∧ u*v*d<2*(p*q*r) ∧ B*Q u (v*d)<Q u d := by
  filter_upwards [unbounded hp hq ho hb 4] with r h hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  obtain ⟨u,v,d,hu,hv',ho',hd,hl,he⟩ := h hr (two_m (by omega) hv hw)
  exact ⟨u,v,d,hu,hv',ho',by omega,hl,he⟩

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.unbounded
#print axioms SuperGrowth.Triple.drop
