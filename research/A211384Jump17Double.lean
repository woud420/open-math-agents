import A211384Jump17Odd

/-!
# At least two distinct losses at scale two

The first quotient two provides two distinct prime dilations. If a
quotient three comes first, that first quotient three forces two more
losses or a separate odd loss at a divisor of its predecessor.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

def TwoLoss (H C d : ℕ) : Prop :=
  ∃ p q : ℕ, p ∈ d.primeFactors ∧ q ∈ d.primeFactors ∧ p≠q ∧
    H≤d/p ∧ H≤d/q ∧ mult 2 d<C ∧ C≤ mult 2 (d/p) ∧ C≤ mult 2 (d/q)

theorem Failure.both (hf : Failure 2 H C d) (hh : H≤B)
    (hs : Simultaneous B d) : TwoLoss B C d := by
  obtain ⟨p,q,hp,hq,hne,hu,hv⟩ := hs
  have hd := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  exact ⟨p,q,hp,hq,hne,hu,hv,hf.low,hf.prior _ (hh.trans hu)
    (Nat.div_lt_self hd (Nat.prime_of_mem_primeFactors hp).one_lt),hf.prior _ (hh.trans hv)
    (Nat.div_lt_self hd (Nat.prime_of_mem_primeFactors hq).one_lt)⟩

theorem joint_first (hn : 7≤n) (hv : mult 2 n=2) (he : ¬Earlier (2*n)) :
    ∃ d, 2500000<d ∧ d≤n ∧ Failure 2 7 3 d ∧ mult 2 d=2 ∧
      TwoLoss 32 3 d ∧ (TwoLoss 81 3 d ∨ ∃ q : ℕ, q.Prime ∧ (d=32*q ∨ d=64*q)) ∧
      ((Failure 2 8 4 d ∧ a d=M d ∧ 2*a (d-1)<a d ∧ TwoLoss 32 4 d) ∨
        ∃ m, 2500000< m ∧ m<d ∧ Failure 2 8 4 m ∧ mult 2 m=3 ∧
          (TwoLoss 8 4 m ∨ IsolatedBinary m ∧ OddDivisorLoss m)) := by
  obtain ⟨d,hd,hf⟩ := failure (H:=7) (k:=2) (C:=3) hn (by omega)
  have h₀ := hf.start
  have h₁ := hf.low
  have h₂ := mult_lower (show 0<d by omega) 2
  have hvd : mult 2 d=2 := by omega
  have hd₀ := low_double h₀ hvd
  have hw := hf.prior (d-1) (by omega) (by omega)
  have he' : ¬Earlier (2*d) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  have hj := joint32 (by omega) hvd hw he'
  refine ⟨d,hd₀,hd,hf,hvd,hf.both (by decide) hj,?_,?_⟩
  · exact (joint_near (by omega) hvd hw he').imp_left (hf.both (by decide))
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
    · exact .inl ⟨h₃,hh,by omega,h₃.both (by decide) hj⟩
    omega
  have h₄ := hf.prior m (by omega) e
  have h₅ := hl.2.1
  have hem : ¬Earlier (2*m) := fun ⟨i,hi,hb⟩ => he' ⟨i,by omega,hb⟩
  refine .inr ⟨m,hm₀,e,h₃,by omega,?_⟩
  exact (first_four hl hem).imp (h₃.both le_rfl) (fun h => ⟨h,earlier_odd hl h⟩)

end A211384Jump17
#print axioms A211384Jump17.Failure.both
#print axioms A211384Jump17.joint_first
