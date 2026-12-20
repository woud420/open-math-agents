import A211384Track22FiniteCofaceForwardWeight
import A211384Track22Dyadic

/-!
# Total contributions of the doubling corrections
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def forwardWeights (p x : Nat) (l : List Nat) := (l.map (forwardWeight p x)).prod

theorem forward_weights_small (ht : TieLeast p (p*x)) (hp : 3≤p) (hx : 0<x)
    (hc : p≤19) (hl : ∀ i∈l, Removed p x i) (ho : l.Pairwise (· > ·)) :
    forwardWeights p x l≤Q 2 x := by
  have hv := q_pos (by decide : 0<2) hx
  induction l with
  | nil => exact hv
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hi',ho⟩ := List.pairwise_cons.mp ho
    rw [forwardWeights,List.map_cons,List.prod_cons,forwardWeight]
    split
    · rw [Nat.one_mul];exact ih hl ho
    rename_i he
    have hh : (l.map (forwardWeight p x)).prod=1 := by
      apply List.prod_eq_one
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      rw [forwardWeight,if_pos]
      by_contra! ha
      have := hi' j hj
      have hm := forward_weight_small ht hp hi hc he
      have hn := forward_weight_small ht hp (hl j hj) hc (by omega)
      omega
    rw [hh,Nat.mul_one]

theorem forward_weights_bound (l : List Nat) (hx : 0<x) (p : Nat) :
    forwardWeights p x l≤Q 2 x^l.length := by
  induction l with
  | nil => simp [forwardWeights]
  | cons i l ih =>
    rw [forwardWeights,List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ']
    apply Nat.mul_le_mul _ ih
    rw [forwardWeight]
    split
    · exact q_pos (by decide) hx
    exact le_rfl

end A211384Rounding
#print axioms A211384Rounding.forward_weights_small
#print axioms A211384Rounding.forward_weights_bound
