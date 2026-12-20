import A211384Track22FiniteCornerKept

/-!
# A single large prime power retained through a prescribed cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerLive (p q z m b r c : Nat) :=
  ∃ i j t k, CornerIndex z i ∧ CornerIndex z j ∧ IsPrime t ∧ 0<k ∧ b<t^k ∧
    t^k∣cornerKept p q z m i j ∧ t^k∣residual (requirement p q z) m ∧
    CornerSupply p z b (t^k) i ∧ CornerSupply q z b (t^k) j ∧
    c<cornerDiscount p q z m (Nat.lcmUpto b) (i,j)^cornerCost r z i j

theorem corner_live (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) (hd : 3≤b) (hm : 0<m)
    (hr : z≤r*z.totient) (hc : 0<c)
    (ht : 2^(10*b*(2*z.log2-1))*(c*m)<requirement p q z) :
    CornerLive p q z m b r c := by
  rw [Nat.pow_mul] at ht
  obtain ⟨i,j,hi,hj,hl⟩ := corner_clean_surplus hp hq hz ha hb (Nat.lcmUpto_pos b) hm hr
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (tie_lcm_limit b) _)) ht)
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hu := corner_raw_need hp' hq' hz' hi hj
  have hv : 0<cornerKept p q z m i j := Nat.gcd_pos_of_pos_left _
    (Nat.pos_of_dvd_of_pos (residual_dvd _ m) (Nat.pos_of_dvd_of_pos hu
      (requirement_pos hp' hq' hz')))
  have hn : ¬cornerKept p q z m i j∣Nat.lcmUpto b := by
    intro hh
    have h₁ : cornerDiscount p q z m (Nat.lcmUpto b) (i,j)∣1 :=
      (residual_spec hv).mpr (by rw [Nat.one_mul];exact hh)
    rw [Nat.eq_one_of_dvd_one h₁,Nat.one_pow] at hl
    omega
  obtain ⟨t,k,ht,hk,he,hf⟩ := corner_factor hv (Nat.lcmUpto_pos b) hn
  obtain ⟨hs,hy⟩ := corner_kept_survives hp' hq' hz' hi hj he
  have hg := Nat.dvd_trans hy (corner_charge hp' hq' hi.1 hj.1)
  have hh := Nat.dvd_trans hy (corner_new_raw (z:=z) hp' hq' hi.1 hj.1)
  have hw : b<t^k := Nat.lt_of_not_ge (fun hv=>hf
    (tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hv))
  exact ⟨i,j,t,k,hi,hj,ht,hk,hw,he,hs,
    corner_supply hp hq hz' hi hj hd hw hh (Nat.dvd_trans hg (Nat.gcd_dvd_left ..)),
    corner_supply hq hp hz' hj hi hd hw (by rwa [corner_link_swap]) (Nat.dvd_trans hg
      (Nat.gcd_dvd_right ..)),hl⟩

end A211384Rounding
#print axioms A211384Rounding.corner_live
