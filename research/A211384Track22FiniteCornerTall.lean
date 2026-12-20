import A211384Track22FiniteCornerSpend

/-!
# Two large sources at arbitrary simultaneous depths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerTall (p z k i : Nat) :=
  CornerIndex z i ∧ ¬a (p*i)∣cornerFund p z k*a z ∧
    z^(k+1)≤(spanOffset p z (k+1) 9*i)^(k+2) ∧
    ((spanOffset p z (k+1) 9)^((k+2)*(k+1))<z →
      z^k< i^(k+1) ∧ (z/i)^(k+1)<z)

theorem corner_tall (hp : 0<p) (hz : 1<z) (hi : i∈tieSupply p z (cornerFund p z k*a z)) :
    CornerTall p z k i := by
  obtain ⟨hu,hh,hd,he⟩ := tie_supply_iff.mp hi
  exact ⟨⟨hu,hh,hd⟩,he,Nat.le_of_not_lt (fun h=>he (span_budget_all hp hz hd (by decide : 0<9) h)),
    fun hc=>span_budget_fresh hp hz hc (by decide : 0<9) hi⟩

def CornerReach (p q z b r k d : Nat) :=
  ∃ i j, CornerTall p z k i ∧ CornerTall q z d j ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    Nat.sqrt (a (z-1))<cornerCut p q z (Nat.lcmUpto b) (i,j)^cornerCost r z i j

theorem Peak.corner_reach (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : cornerFee b z^4≤a (z-1)) (hr : z≤r*z.totient) (k d : Nat) :
    CornerReach p q z b r k d := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  have hv : 0<cornerFund p z k*cornerFund q z d :=
    Nat.mul_pos (span_budget_pos hp' hz' _ _) (span_budget_pos hq' hz' _ _)
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have hy := step_base_size (by omega : 26≤z)
  obtain ⟨i,j,hi,hj,hn,hl⟩ := corner_rest_surplus hp hq (by omega) ha hb (Nat.lcmUpto_pos b) hv hr
    (Nat.sqrt_pos.mpr (by omega : 0<a (z-1))) (h.corner_spend hz hs hf hh ht k d)
  obtain ⟨h₁,h₂⟩ := corner_rest_independent hp.large hq.large hz' hi hj hn
  have hu : 1<cornerRaw p q z i j := by
    have hw := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz' hi hj)
      (requirement_pos hp' hq' hz')
    by_contra! he
    exact hn (by rw [show cornerRaw p q z i j=1 by omega];exact Nat.one_dvd _)
  exact ⟨i,j,corner_tall hp' (by omega) h₁,corner_tall hq' (by omega) h₂,
    fun he=>corner_link_sep hp hq hz' he hi.1 hj.1 hi.2.2 hj.2.2 hu (Nat.dvd_refl _),hl⟩

end A211384Rounding
#print axioms A211384Rounding.corner_tall
#print axioms A211384Rounding.Peak.corner_reach
