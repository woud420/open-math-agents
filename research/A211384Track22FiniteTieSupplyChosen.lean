import A211384Track22FiniteTieSupplyMin

/-!
# Each selected deletion contributes more than the full numerical allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieOmit (p d : Nat) (l : List Nat) (i : Nat) :=
  tieFund p d (l.filter (· != i))

theorem tie_supply_chosen (hp : IsPrime p) (hx : 0<x) (hd : a x∣d)
    (hc : 0<d) (hb : 0<b) :
    ∃ l, TieSupplyMin p x d b l ∧ ∀ i∈l, b*tieOmit p d l i<tieFund p d l := by
  have hp' := hp.large
  let R := fun j=>∃ l : List Nat, l.length=j ∧ TieSupplyMin p x d b l
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) hx
  have he : ∃ j, R j := by
    refine ⟨_,l,rfl,ho,fun _ hi=>(hl _).mp hi,?_⟩
    have hh := tie_fund_pos (by omega : 0<p) hc (fun i hi=>
      Nat.pos_of_dvd_of_pos ((hl i).mp hi).dvd hx)
    exact Nat.le_trans (Nat.le_of_dvd hh (tie_supply_cover hp hx hd hl))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos hb))
  obtain ⟨_,⟨m,rfl,hm⟩,ht⟩ := least_of_exists he
  refine ⟨m,hm,?_⟩
  intro i hi
  by_contra! hh
  have hv := tie_filter_short hi
  apply ht _ hv
  refine ⟨_,rfl,hm.1.filter _,fun _ hd=>hm.2.1 _ (List.mem_filter.mp hd).1,?_⟩
  have hl' := tie_supply_length hx hm.1 hm.2.1
  have h₁ := Nat.le_trans hm.2.2 (Nat.mul_le_mul_left _ hh)
  rw [←Nat.mul_assoc,←Nat.pow_succ] at h₁
  exact Nat.le_trans h₁ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))

theorem TieSupplyMin.omit (h : TieSupplyMin p x d b l)
    (hp : 0<p) (hx : 0<x) (i : Nat) :
    d∣tieOmit p d l i ∧ ∀ j∈l, j≠i → a (p*j)∣tieOmit p d l i := by
  have ht := tie_fund_base (b:=d) hp (l:=l.filter (· != i)) (fun j hj=>
    Nat.pos_of_dvd_of_pos (h.2.1 _ (List.mem_filter.mp hj).1).dvd hx)
  exact ⟨ht.1,fun j hj he=>ht.2 _ (List.mem_filter.mpr ⟨hj,by simp [he]⟩)⟩

theorem TieSupplyMin.increase (h : TieSupplyMin p x d b l)
    (hp : 0<p) (hx : 0<x) (_hi : i∈l)
    (he : a (p*i)∣c) (hc : tieOmit p d l i∣c) :
    tieFund p d l∣c := by
  have ht := h.omit hp hx i
  apply (tie_fund_dvd hp (fun _ hj=>Nat.pos_of_dvd_of_pos (h.2.1 _ hj).dvd hx)).mpr
  refine ⟨Nat.dvd_trans ht.1 hc,?_⟩
  intro j hj
  by_cases h₀ : j=i
  · exact h₀ ▸ he
  exact Nat.dvd_trans (ht.2 _ hj h₀) hc

end A211384Rounding
#print axioms A211384Rounding.tie_supply_chosen
#print axioms A211384Rounding.TieSupplyMin.omit
#print axioms A211384Rounding.TieSupplyMin.increase
