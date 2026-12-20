import A211384Track22FiniteCofaceForwardOddFee

/-!
# The remaining binary deletions after treating the smallest one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem Prior.forward_even_tail (h : Prior n) (hw : w<n) (ht : TieLeast 2 (2*x))
    (hs : SmallFour (2*x)) (hx : 0<x)
    (hd : 3*(2*x)≤4*w) (hl : ∀ i∈l, Removed 2 x i ∧ 5*i≤x)
    (ho : l.Pairwise (· > ·)) (hc : l.length≤4) :
    fee 2 l^2*a (Nat.sqrt (2*x))^3≤a w^4 := by
  have hv : Nat.sqrt (2*x)≤w := by
    have := Nat.sqrt_lt_self (by omega : 1<2*x)
    have := Nat.sqrt_le (2*x)
    by_contra! hh
    have := Nat.mul_le_mul (by omega : 2≤Nat.sqrt (2*x)) hh.le
    omega
  have hh : fee 2 l^2*(l.map a).prod≤a w^l.length := by
    clear hc ho
    induction l with
    | nil => simp [fee_nil]
    | cons i l ih =>
      obtain ⟨⟨hi,hi'⟩,hl⟩ := List.forall_mem_cons.mp hl
      have ha := h.forward_double hw (ht.large hs hx hi) (by omega)
      rw [fee_cons,Nat.mul_pow,List.map_cons,List.prod_cons,List.length_cons,
        show a w^(l.length+1)=a w*a w^l.length from Nat.pow_succ']
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul ha (ih hl))
  have hu := forward_reserve ht hs hx (fun i hi=>(hl i hi).1) ho
  have ha : a (Nat.sqrt (2*x))^3≤(l.map a).prod*a w^(4-l.length) := by
    refine le_trans ?_ (Nat.mul_le_mul hu (Nat.pow_le_pow_left (term_mono hv) (4-l.length)))
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (positive (Nat.le_sqrt.mpr (by omega))) (by omega)
  refine le_trans (Nat.mul_le_mul_left _ ha) ?_
  rw [←Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ hh)
  rw [←Nat.pow_add,Nat.add_sub_of_le hc]

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_even_tail
