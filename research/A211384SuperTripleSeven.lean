import A211384SuperTripleWide
import A211384SuperTripleTiny
import A211384SuperTripleLocal

/-!
# An absolute bound of seven on both earlier prime scales
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

theorem multiple (hp : p.Prime) (hq : q.Prime) (ho : p<q)
    (he : ¬(p=2 ∧ (q=5 ∨ q=7))) (hb : 0<B) (G : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(p*q*r)) ≤ G*M (p*q*r) →
      Small (2*(p*q*r)) r B := by
  filter_upwards [growth p q (price p q G B) hb hp.pos hq.pos] with r hg hr ha
  exact reduction hp hq ho he hr.pos hb le_rfl
    (charge hp hq hr hb ha hr.pos (by omega)) (hg r)

def Earlier (N r B : ℕ) :=
  ∃ x y d, x.Prime ∧ y.Prime ∧ (x≠2 ∨ y≠2) ∧ x≤7 ∧ y≤7 ∧
    r≤3*d ∧ x*y*d<N ∧ B*Q x (y*d)<Q x d

theorem seven (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hb : 0<B) (G : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(p*q*r)) ≤ G*M (p*q*r) →
      Earlier (2*(p*q*r)) r B := by
  by_cases he : p=2 ∧ (q=5 ∨ q=7)
  · obtain ⟨rfl,h⟩ := he
    exact tiny_even h hb G
  filter_upwards [multiple hp hq ho he hb G] with r h hr ha
  obtain ⟨x,y,d,hx,hy,ho',hx',hy',_,hd,hl,h₀⟩ := h hr ha
  exact ⟨x,y,d,hx,hy,ho',hx',hy',by omega,hl,h₀⟩

theorem drop (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hb : 0<B) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (p*q*r)=2 → 2 < Q 2 (p*q*r-1) →
      ∃ x y d, x.Prime ∧ y.Prime ∧ x≤y ∧ 3≤y ∧ y≤7 ∧
        r≤3*d ∧ x*y*d<2*(p*q*r) ∧ Loss x y B d ∧ Loss y x B d := by
  filter_upwards [seven hp hq ho hb 4] with r h hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  obtain ⟨x,y,d,hx,hy,ho',hx',hy',hd,hl,h₀⟩ := h hr (two_m (by omega) hv hw)
  have h₁ := (loss_symm (by have := hr.pos;omega : 0<d) hx.pos hy.pos (B:=B)).mp h₀
  have := hx.two_le
  have := hy.two_le
  rcases le_total x y with h|h
  · exact ⟨x,y,d,hx,hy,h,by omega,hy',hd,hl,h₀,h₁⟩
  exact ⟨y,x,d,hy,hx,h,by omega,hx',hd,by rwa [mul_comm y x],h₁,h₀⟩

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.seven
#print axioms SuperGrowth.Triple.Seven.drop
