import A211384Track22FiniteGreedyOriginTowerStep

/-!
# Trace a prescribed large prime power to two nearby earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginTrace (p q z t k b s i j : Nat) :=
  CornerIndex z i ∧ CornerIndex z j ∧ z/i<originCeiling p s ∧ z/j<originCeiling q s ∧
  t^(k+b+1)∣cornerRaw p q z i j ∧
  t^(b+1)∣multiplier (p*i) ∧ t^(b+1)∣multiplier (q*j)

theorem Prior.origin_trace (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hz : 1<z) (hn : z≤n) (hc : ¬Nat.Prime z) (ht : IsPrime t)
    (hx : a (z-1)<(t^(k+1))^s) (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hv : k+m*b<(cornerRaw p q z i j).factorization t)
    (hm : originHeightPair p q s≤originDepth z i j+m) :
    ∃ u v, u∣i ∧ v∣j ∧ OriginTrace p q z t k b s u v := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  induction m generalizing i j with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at hv
    have he := h.origin_depth_small hp hq hz hn hc hi hj
      (origin_raw_factor hp' hq' hi hj ht hv) hx
    omega
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at hv
    rcases origin_stair hp hq (by omega) hi hj ht hv with he|⟨x,y,ha,hb,hu,hv,hd,he⟩
    · have hh := origin_raw_factor hp' hq' hi hj ht
        (show k+b<(cornerRaw p q z i j).factorization t by omega)
      have h₀ := h.origin_power_sides hp hq hz hn hc hi hj
        (Nat.dvd_trans (Nat.pow_dvd_pow t (by omega : k+1≤k+b+1)) hh) hx
      exact ⟨i,j,Nat.dvd_refl _,Nat.dvd_refl _,hi,hj,h₀.1,h₀.2,hh,he⟩
    obtain ⟨u,v,hu',hv',hw⟩ := ih ha hb he (by omega)
    exact ⟨u,v,Nat.dvd_trans hu' hu,Nat.dvd_trans hv' hv,hw⟩

theorem Prior.origin_trace_top (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hz : 1<z) (hn : z≤n) (hc : ¬Nat.Prime z) (ht : IsPrime t)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hx : a (z-1)<(t^(k+1))^s)
    (hv : k+originHeightPair p q s*b<(requirement p q z).factorization t) :
    ∃ i j, OriginTrace p q z t k b s i j := by
  obtain ⟨i,j,hi,hj,he⟩ := joint_value_source hp hq (by omega) ha hb ht hv
  obtain ⟨u,v,_,_,hw⟩ := h.origin_trace hp hq hz hn hc ht hx hi hj he (by omega)
  exact ⟨u,v,hw⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_trace
#print axioms A211384Rounding.Prior.origin_trace_top
