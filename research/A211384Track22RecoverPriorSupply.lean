import A211384Track22RecoverPriorGrid

/-!
# Two earlier greedy steps sharing a prime power larger than a logarithmic cutoff
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

def PriorSupply (p q z b c m : Nat) :=
  ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ t^n∣cornerNew p q z i j ∧
    t^n∣residual (requirement p q z) c ∧
    CornerSupply p z b (t^n) i ∧ CornerSupply q z b (t^n) j ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ t^n∣residual (lossDiv p q (Nat.lcm i j)) c)) ∧
    PriorGrid p q z c m (t^n) i j

theorem prior_supply_core {m : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z) (hb : 3≤b)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (he : ¬originJoint p q z (priorTotal p q z c m) i j∣Nat.lcmUpto b) :
    PriorSupply p q z b c m := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  obtain ⟨t,n,ht,hn,hw,hd⟩ := origin_prime (origin_joint_pos hp' hq' hi.1 hj.1) he
  have hl := Nat.dvd_trans hd (Nat.gcd_dvd_left ..)
  have hu := Nat.dvd_trans hd (Nat.gcd_dvd_right ..)
  have hv := corner_raw_need hp' hq' hz' hi hj
  have hr := requirement_pos hp' hq' hz'
  have hx := Nat.pos_of_dvd_of_pos hv hr
  have hg := Nat.dvd_trans hu (corner_charge hp' hq' hi.1 hj.1)
  have hh := Nat.dvd_trans hl (residual_dvd ..)
  refine ⟨i,j,t,n,ht,hn,hw,hu,Nat.dvd_trans hl (corner_restrict hx hr hv (prior_total_dvd ..)),
    corner_supply hp hq hz' hi hj hb hw hh (Nat.dvd_trans hg (Nat.gcd_dvd_left ..)),
    corner_supply hq hp hz' hj hi hb hw (by rwa [corner_link_swap]) (Nat.dvd_trans hg
      (Nat.gcd_dvd_right ..)),fun hn=>corner_link_sep hp hq hz' hn hi.1 hj.1
      hi.2.2 hj.2.2 (by omega : 1<t^n) hh,?_,prior_grid_all hp' hq' hi hj (by omega) hd⟩
  have hm := Nat.lcm_dvd hi.2.2 hj.2.2
  rcases (Nat.le_of_dvd hz' hm).eq_or_lt with h|h
  · exact .inl h
  have hv' := Nat.lcm_pos hi.1 hj.1
  have ha := corner_earlier hp' hq' hi.1 hj.1 hv' h hm (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
  have hh' : 0<lossDiv p q (Nat.lcm i j) :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp' hv')
  exact .inr ⟨h,Nat.dvd_trans hl (corner_restrict hx hh' ha (prior_total_dvd ..))⟩


theorem prior_lcm (hk : 10*b*k ≤ Nat.log 2 z) (hz : 0<z) : (Nat.lcmUpto b)^k ≤ z := by
  apply le_trans (Nat.pow_le_pow_left (tie_lcm_limit b) _)
  rw [←Nat.pow_mul]
  exact le_trans (Nat.pow_le_pow_right (by decide : 0<2) hk) (Nat.pow_log_le_self _ hz.ne')

theorem prior_supply (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q c b, Peak p q z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c ≤ z^(m*#z.primeFactors) →
      3 ≤ b → 5120*b ≤ Nat.log 2 z → PriorSupply p q z b c m := by
  filter_upwards [prior_share m,eventually_ge_atTop 27] with z hw hz
  intro p q c b h hs hf hh hc hc' hb hb'
  have ht : (Nat.lcmUpto b)^512 ≤ z := prior_lcm (by omega) (by omega)
  obtain ⟨i,j,hi,hj,he⟩ := hw p q c _ h hs hf hh hc hc' (Nat.lcmUpto_pos _) ht
  exact prior_supply_core h.pair.left h.pair.right h.base hb hi hj he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_supply_core
#print axioms A211384Rounding.LastFall.prior_lcm
#print axioms A211384Rounding.LastFall.prior_supply
