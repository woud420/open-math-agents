import A211384Track22FiniteTieSupplySlice

/-!
# Every row required by a numerical minimum has a large private increment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieSupplyMin.slice {j : Nat} (h : TieSupplyMin p x d b l) (hp : 0<p) (hx : 0<x)
    (hi : i∈l) (hj : j∈tieSlice p i (tieOmit p d l i)) :
    j∈tieSupply p x (tieOmit p d l i) ∧ j∣i ∧ ∀ s∈l, s≠i → ¬j∣s := by
  have hd := h.2.1 _ hi
  have hm := Nat.pos_of_dvd_of_pos hd.dvd hx
  obtain ⟨hj,hv,hh⟩ := (tie_slice_iff hm).mp hj
  refine ⟨tie_supply_iff.mpr ⟨hj,Nat.lt_of_le_of_lt (Nat.le_of_dvd hm hv)
    (hd.lt hx),Nat.dvd_trans hv hd.dvd,hh⟩,hv,?_⟩
  intro s hs hn hd
  exact hh (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hd)) ((h.omit hp hx i).2 s hs hn))

theorem TieSupplyMin.slice_count (h : TieSupplyMin p x d b l) (hp : 0<p) (hx : 1<x)
    (hi : i∈l) (hw : x≤w^(k+1))
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (hd : tieBudget p x (k+1) 8*a x∣d) :
    (tieSlice p i (tieOmit p d l i)).length≤w := by
  have hp' := h.omit hp (by omega) i
  apply tie_supply_cut_count (s:=0) (by omega : 0<x) (Nat.zero_le _)
    (List.pairwise_reverse.mpr (List.pairwise_lt_range.filter _))
  intro j hj
  have hh := (h.slice hp (by omega) hi hj).1
  refine ⟨(tie_supply_iff.mp hh).2.2.1,Nat.zero_le _,?_⟩
  exact Nat.lt_of_not_ge (fun ht=>Nat.not_lt_of_ge (Nat.le_trans hw (Nat.pow_le_pow_left ht _))
    (tie_supply_cut hp hx hh hg (Nat.dvd_trans hd hp'.1)).2)

theorem TieSupplyMin.slice_extra (h : TieSupplyMin p x d (b^w) l)
    (hp : IsPrime p) (hx : 1<x) (hi : i∈l) (hb : 0<b) (hw : x≤w^(k+1))
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (hd : tieBudget p x (k+1) 8*a x∣d) (hc : 0<d)
    (hh : b^w*tieOmit p d l i<tieFund p d l) :
    ∃ j∈tieSlice p i (tieOmit p d l i), b<tieIncrement p (tieOmit p d l i) j := by
  have hp' := hp.large
  have hi' := h.2.1 _ hi
  have ho := h.omit (by omega) (by omega) i
  have hd' : 0<tieOmit p d l i := tie_fund_pos (by omega) hc (fun j hj=>
    Nat.pos_of_dvd_of_pos (h.2.1 _ (List.mem_filter.mp hj).1).dvd (by omega))
  have ha : a i∣tieOmit p d l i :=
    Nat.dvd_trans (divides hi'.dvd) (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_trans hd ho.1))
  by_contra! ht
  obtain ⟨c,hc,h₁,h₂,h₃⟩ := tie_increment_slice hp (Nat.pos_of_dvd_of_pos hi'.dvd (by omega))
    hd' ha hb ht
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_dvd hc (h.increase (by omega) (by omega) hi h₂ h₁))
    (Nat.le_trans h₃ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb
      (h.slice_count (by omega) hx hi hw hg hd))))) hh

end A211384Rounding
#print axioms A211384Rounding.TieSupplyMin.slice
#print axioms A211384Rounding.TieSupplyMin.slice_count
#print axioms A211384Rounding.TieSupplyMin.slice_extra
