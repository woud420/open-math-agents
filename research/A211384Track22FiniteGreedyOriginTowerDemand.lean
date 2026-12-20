import A211384Track22FiniteGreedyOriginTowerRise

/-!
# Either the residual requirement has large prime support or two earlier multipliers share a large prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginDemand (p q z c s : Nat) :=
  ∃ t w i j, IsPrime t ∧ t^w∣residual (requirement p q z) c ∧
    a (z-1)<(t^w)^(2*s) ∧ OriginLargePower p q z (2*s) t w i j

theorem Peak.origin_demand (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (he : (2*c)^2≤a (z-1))
    (ho : (residual (requirement p q z) c).primeFactors.card≤s) :
    OriginDemand p q z c s := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ht,ht'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hy := lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 (corner_slot_limit hp.large hq.large hz'))
  obtain ⟨t,w,ht₁,hd,hx⟩ := origin_tower_mass (requirement_pos hp' hq' hz')
    (lt_trans (by omega) (above (by omega))) hc hy he ho
  obtain ⟨i,j,hv⟩ := h.before.origin_large_power hp hq h.base hv hn ht₁ ht ht'
    (Nat.dvd_trans hd (residual_dvd ..)) hx
  exact ⟨t,w,i,j,ht₁,hd,hx,hv⟩

def originDemandPrice (p q s : Nat) :=
  2*originHeightPair p q (2*(2*s))*(2*s)

theorem OriginDemand.power (h : OriginDemand p q z c s) :
    ∃ i j t b, IsPrime t ∧ 0<b ∧ CornerIndex z i ∧ CornerIndex z j ∧
      z/i<originCeiling p (2*(2*s)) ∧ z/j<originCeiling q (2*(2*s)) ∧
      t^b∣multiplier (p*i) ∧ t^b∣multiplier (q*j) ∧ t^b∣cornerRaw p q z i j ∧
      a (z-1)<(t^b)^originDemandPrice p q s := by
  obtain ⟨t,w,i,j,ht,_,hx,b,hb,hi,hj,hu,hv,hd,h₁,h₂⟩ := h
  refine ⟨i,j,t,b+1,ht,by omega,hi,hj,hu,hv,h₁,h₂,
    Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) hd,?_⟩
  rw [originDemandPrice,Nat.pow_mul,←Nat.pow_mul t]
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) hb) _)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_demand
#print axioms A211384Rounding.OriginDemand.power
