import A211384Track22FiniteTieForceDescent

/-!
# Covering the modulus by exactly the missing greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieSupply (p x b : Nat) :=
  ((List.range x).filter (fun i=>decide (0< i ∧ i∣x ∧ ¬a (p*i)∣b))).reverse

theorem tie_supply_iff : i∈tieSupply p x b ↔ 0< i ∧ i<x ∧ i∣x ∧ ¬a (p*i)∣b := by
  rw [tieSupply,List.mem_reverse,List.mem_filter,List.mem_range,decide_eq_true_eq]
  tauto

theorem tie_supply_order (p x b : Nat) : (tieSupply p x b).Pairwise (· > ·) :=
  List.pairwise_reverse.mpr (List.pairwise_lt_range.filter _)

theorem tie_supply_dvd (hp : IsPrime p) (hx : 0<x) (hb : a x∣b) :
    modulus (p*x)∣tieGreedy p (tieSupply p x b)*b := by
  have hp' := hp.large
  have hl : ∀ i∈tieSupply p x b, 0< i ∧ a i∣b := by
    intro i hi
    obtain ⟨hi,_,hv,_⟩ := tie_supply_iff.mp hi
    exact ⟨hi,Nat.dvd_trans (divides hv) hb⟩
  have he : ∀ j, 0<j → j<x → j∣x → j∈tieSupply p x b ∨ a (p*j)∣b := by
    intro j hj hh hv
    by_cases h : a (p*j)∣b
    · exact .inr h
    exact .inl (tie_supply_iff.mpr ⟨hj,hh,hv,h⟩)
  have hh := tie_fund_base (b:=b) (by omega : 0<p) (fun i hi=>(hl i hi).1)
  apply Nat.dvd_trans (b:=tieFund p b (tieSupply p x b))
  · apply tie_fund_mod hp hx (Nat.dvd_trans hb hh.1)
    intro j hj hh' hv
    exact (he j hj hh' hv).elim (hh.2 j) (fun ht=>Nat.dvd_trans ht hh.1)
  apply tie_greedy_dvd hp (tie_supply_order ..) hl
  intro i hi j hj hji hjd
  obtain ⟨_,ht,hv,_⟩ := tie_supply_iff.mp hi
  exact he _ hj (Nat.lt_trans hji ht) (Nat.dvd_trans hjd hv)

end A211384Rounding
#print axioms A211384Rounding.tie_supply_iff
#print axioms A211384Rounding.tie_supply_order
#print axioms A211384Rounding.tie_supply_dvd
