import A211384Track22FiniteTieParentDescent

/-!
# Measuring the joint fresh contribution by Euler totients of its sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_totient_map (f : Nat → Nat) (hp : ∀ i∈l, 0<f i) (_hc : 0<c) (_hb : 0<b)
    (hh : ∀ i∈l, f i^c≤b^i.totient) : (l.map f).prod^c ≤ b^(l.map Nat.totient).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hh,hl⟩ := List.forall_mem_cons.mp hh
    obtain ⟨_,ht⟩ := List.forall_mem_cons.mp hp
    rw [List.map_cons,List.prod_cons,Nat.mul_pow,List.map_cons,List.sum_cons,Nat.pow_add]
    exact Nat.mul_le_mul hh (ih ht hl)

theorem tie_totient_sum (hx : 0<x) (hl : ∀ i∈l, i<x ∧ i∣x)
    (ho : l.Pairwise (· > ·)) :
    (l.map Nat.totient).sum+x.totient≤x := by
  have hh := List.pairwise_cons.mpr ⟨fun i hi=>(hl i hi).1,ho⟩
  have hn : (x::l).Nodup := hh.imp (fun h=>Ne.symm (Nat.ne_of_lt h))
  have hs : (x::l).toFinset ⊆ x.divisors := by
    intro i hi
    rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl|hi
    · exact Nat.mem_divisors_self _ hx.ne'
    exact Nat.mem_divisors.mpr ⟨(hl _ hi).2,hx.ne'⟩
  have hm := Finset.sum_le_sum_of_subset (f:=Nat.totient) hs
  rw [Nat.sum_totient,←Finset.sum_map_toList,
    ((List.toFinset_toList hn).map Nat.totient).sum_eq,List.map_cons,List.sum_cons] at hm
  rwa [Nat.add_comm]

theorem tie_totient_gain (hx : 0<x) (hp : 0<p) (hc : 0<c) (hb : 0<b)
    (hh : ∀ i∈tieSupply p x d, tieIncrement p d i^c≤b^i.totient) :
    tieGain p d (tieSupply p x d)^c*b^x.totient≤b^x := by
  have hl := fun i hi=>tie_supply_iff.mp (show i∈tieSupply p x d from hi)
  have hs := tie_totient_sum hx (fun i hi=>⟨(hl i hi).2.1,(hl i hi).2.2.1⟩)
    (tie_supply_order ..)
  have ht := tie_totient_map (tieIncrement p d) (fun i hi=>tie_increment_pos hp (hl i hi).1)
    hc hb hh
  apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right hb hs

end A211384Rounding
#print axioms A211384Rounding.tie_totient_map
#print axioms A211384Rounding.tie_totient_sum
#print axioms A211384Rounding.tie_totient_gain
