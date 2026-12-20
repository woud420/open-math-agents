import A211384Track22FiniteCofaceForwardCollect

/-!
# Retaining a square-root term at all but one of the deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem forward_reserve (ht : TieLeast p (p*x)) (hs : SmallFour (p*x))
    (hx : 0<x) (hl : ∀ i∈l, Removed p x i) (ho : l.Pairwise (· > ·)) :
    a (Nat.sqrt (p*x))^(l.length-1)≤(l.map a).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hi',ho⟩ := List.pairwise_cons.mp ho
    cases l with
    | nil =>
      simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel,Nat.pow_zero,
        List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
      exact positive (Nat.pos_of_dvd_of_pos hi.dvd hx)
    | cons j l =>
      have hv := ht.root hs hx (hl j (.head _)) hi (hi' j (.head _))
      rw [List.map_cons,List.prod_cons, List.length_cons,Nat.add_sub_cancel]
      rw [show (j::l).length=(j::l).length-1+1 by simp,Nat.pow_succ']
      exact Nat.mul_le_mul (term_mono hv) (ih hl ho)

theorem forward_reserve_two (ht : TieLeast p (p*x)) (hs : SmallFour (p*x))
    (hx : 0<x) (hl : ∀ i∈l, Removed p x i) (ho : l.Pairwise (· > ·))
    (hc : l.length≤6) (hd : 3*(p*x)≤4*w) (hw : 2≤w) :
    a (Nat.sqrt (p*x))^5≤(l.map a).prod*a w^(6-l.length) := by
  have hv : Nat.sqrt (p*x)≤w := by
    have := Nat.sqrt_le (p*x)
    by_contra! hh
    have := Nat.mul_le_mul (le_trans hw hh.le) hh.le
    omega
  have ha := forward_reserve ht hs hx hl ho
  have hb := Nat.pow_le_pow_left (term_mono hv) (6-l.length)
  refine le_trans ?_ (Nat.mul_le_mul ha hb)
  rw [←Nat.pow_add]
  have h₀ : 0<Nat.sqrt (p*x) := Nat.le_sqrt.mpr (by
    have := Nat.mul_pos (Nat.zero_lt_of_lt ht.1.large) hx
    omega)
  exact Nat.pow_le_pow_right (positive h₀) (by omega)

end A211384Rounding
#print axioms A211384Rounding.forward_reserve
#print axioms A211384Rounding.forward_reserve_two
