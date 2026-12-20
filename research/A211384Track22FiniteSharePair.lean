import A211384Track22FiniteShareThird

/-!
# Two surviving primes determine the complete minimal list
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieFree.only_pair (h : TieFree 2 x b (K 2 (q*x)*j) l)
    (hx : 0<x) (hq : 1<q) (hh : TieCluster x l)
    (he : ¬ThreeDistinct (residual (tieShare 2 q x) j)) :
    ∃ t, x=15*t ∧ l=[5*t,3*t] := by
  rcases hh with ⟨i,hi,d,hd,h₁,h₂⟩|⟨i,hi,d,hd,u,hu,h₁,h₂,_⟩
  · have ht : 15∣x := by omega
    obtain ⟨t,ht⟩ := ht
    have hl : ∀ u∈l, u=i ∨ u=d := by
      intro u hu
      by_contra! hv
      exact he (h.third_share twoPrime hq hx hd hi hu (by omega) (by omega) (by omega))
    refine ⟨t,ht,?_⟩
    have ho := h.sorted
    match l with
    | [] => simp at hi
    | [r] =>
      simp only [List.mem_singleton] at hi hd
      omega
    | [r,s] =>
      have := (List.pairwise_cons.mp ho).1 s (.head _)
      have := hl r (.head _)
      have := hl s (.tail _ (.head _))
      rw [show r=5*t by omega,show s=3*t by omega]
    | r::s::w::u =>
      have := (List.pairwise_cons.mp ho).1 s (.head _)
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 w (.head _)
      have := hl r (.head _)
      have := hl s (.tail _ (.head _))
      have := hl w (.tail _ (.tail _ (.head _)))
      omega
  exact False.elim (he (h.third_share twoPrime hq hx hi hd hu (by omega) (by omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.TieFree.only_pair
