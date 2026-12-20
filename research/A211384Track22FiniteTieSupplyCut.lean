import A211384Track22FiniteTieSupply

/-!
# Counting uncovered rows by their distinct small cofactors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_supply_cut_count {l : List Nat} (hx : 0<x) (hs : s≤y)
    (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, i∣x ∧ s≤x/i ∧ x/i<y) :
    l.length+s≤y := by
  induction l generalizing s with
  | nil => simpa using hs
  | cons i l ih =>
    obtain ⟨⟨hi,ha,hb⟩,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ho,ht⟩ := List.pairwise_cons.mp ho
    have h₁ := ih (s:=x/i+1) hb ht (by
      intro j hj
      obtain ⟨hv,_,hh⟩ := hl _ hj
      exact ⟨hv,span_remove_lt hx (Nat.div_mul_cancel hi).symm (Nat.div_mul_cancel hv).symm
        (ho j hj),hh⟩)
    rw [List.length_cons]
    omega

theorem tie_supply_cut (hp : 0<p) (hx : 1<x) (hi : i∈tieSupply p x d)
    (hc : (tieOffset p (k+1) t)^((k+2)*(k+1))<x)
    (hb : tieBudget p x (k+1) t*a x∣d) :
    x^k< i^(k+1) ∧ (x/i)^(k+1)<x := by
  obtain ⟨_,_,hv,hh⟩ := tie_supply_iff.mp hi
  have hg : ¬a (p*i)∣1*(tieBudget p x (k+1) t*a x) := by
    rw [Nat.one_mul]
    exact fun ht=>hh (Nat.dvd_trans ht hb)
  have h₁ := tie_scale_beyond (tie_budget_miss hp hx hv hg) hc (by omega)
  refine ⟨h₁,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=i^(k+1))
  rw [←Nat.mul_pow,Nat.div_mul_cancel hv,@Nat.pow_succ' x k]
  exact Nat.mul_lt_mul_of_pos_left h₁ (by omega)

theorem tie_supply_count (hp : 0<p) (hx : 1<x) (hy : x≤y^(k+1))
    (hc : (tieOffset p (k+1) t)^((k+2)*(k+1))<x)
    (hb : tieBudget p x (k+1) t*a x∣d) :
    (tieSupply p x d).length≤y := by
  apply tie_supply_cut_count (s:=0) (by omega : 0<x) (Nat.zero_le _) (tie_supply_order ..)
  intro i hi
  refine ⟨(tie_supply_iff.mp hi).2.2.1,Nat.zero_le _,?_⟩
  exact Nat.lt_of_not_ge (fun ht=>Nat.not_lt_of_ge
    (Nat.le_trans hy (Nat.pow_le_pow_left ht _)) (tie_supply_cut hp hx hi hc hb).2)

end A211384Rounding
#print axioms A211384Rounding.tie_supply_cut_count
#print axioms A211384Rounding.tie_supply_cut
#print axioms A211384Rounding.tie_supply_count
