import A211384Edge18Joint
import A211384Low18Nine

/-!
# Two simultaneous losses at each first crossing
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem crossings (hn : 7≤n) (hv : mult 2 n=2) (he : ¬Earlier (2*n)) :
    ∃ d, 2500000<d ∧ d≤n ∧ Failure 2 7 3 d ∧ mult 2 d=2 ∧
      TwoLoss 64 3 d ∧
      ((Failure 2 8 4 d ∧ a d=M d ∧ 2*a (d-1)<a d ∧ TwoLoss 81 4 d) ∨
        ∃ m, 2500000< m ∧ m<d ∧ Failure 2 8 4 m ∧ mult 2 m=3 ∧
          TwoLoss 9 4 m ∧ (TwoLoss 16 4 m ∨
            ∃ q : ℕ, q.Prime ∧ m=9*q ∧ M m=5*a (3*q) ∧ a m=15*a (3*q) ∧
              a (2*m)=45*a (3*q) ∧ mult 2 (m-1)=4 ∧ mult 2 (3*q)=5 ∧
              12∣a (3*q) ∧ ¬5∣a (3*q))) := by
  obtain ⟨d,hd,hf⟩ := failure (H:=7) (k:=2) (C:=3) hn (by omega)
  have h₀ := hf.start
  have h₁ := hf.low
  have h₂ := mult_lower (show 0<d by omega) 2
  have hvd : mult 2 d=2 := by omega
  have hd₀ := low_double h₀ hvd
  have hw := hf.prior (d-1) (by omega) (by omega)
  have he' : ¬Earlier (2*d) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  have hj := joint64 (by omega) hvd hw he'
  refine ⟨d,hd₀,hd,hf,hvd,hf.both (by decide) hj,?_⟩
  obtain ⟨m,hm,hl⟩ := first_below (show 155≤d by omega) (by omega)
  have hm₀ := hl.large
  have h₃ : Failure 2 8 4 m := ⟨by omega,by have := hl.2.1;omega,fun _ hx hy => before_low hl hx hy⟩
  rcases hm.eq_or_lt with e|e
  · subst m
    have hx := h₃.floor (z:=d-1) (by omega) (by omega)
    have hy := increasing (show 2*(d-1)<2*d by omega)
    rw [mult_eq 2 d,hvd] at hy
    have hg := greedy d (by omega)
    rcases (drop_two (by omega) hvd hw).2.1 with hh|hh
    · exact .inl ⟨h₃,hh,by omega,h₃.both (by decide) (joint81 hl hvd he')⟩
    omega
  have h₄ := hf.prior m (by omega) e
  have h₅ := hl.2.1
  have hem : ¬Earlier (2*m) := fun ⟨i,hi,hb⟩ => he' ⟨i,by omega,hb⟩
  refine .inr ⟨m,hm₀,e,h₃,by omega,h₃.both (by decide) (joint9 hl hem),?_⟩
  rcases joint16 hl hem with hs|⟨q,hq,rfl⟩
  · exact .inl (h₃.both (by decide) hs)
  rw [show 2*(9*q)=18*q by omega] at hem ⊢
  exact .inr ⟨q,hq,rfl,A211384Low18.first_nine hl hq hem⟩

end A211384Edge18
#print axioms A211384Edge18.crossings
