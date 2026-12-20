import A211384Track22FiniteGreedyOriginTowerWalk

/-!
# A fixed fraction of each large prime power survives simultaneously on the earlier multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_split_cost (hw : 0<w) (hm : 0<m) :
    ∃ b, (w-1)/2+m*b<w ∧ w≤(b+1)*(2*m) := by
  let k := (w-1)/2
  let b := (w-1-k)/m
  have h₀ := Nat.mul_div_le (w-1-k) m
  have h₁ := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self b)
  change w-1-k<(b+1)*m at h₁
  refine ⟨b,?_,?_⟩
  · change m*b≤w-1-k at h₀
    unfold k at h₀
    omega
  rw [Nat.mul_left_comm]
  unfold k at h₁
  omega

def OriginLargePower (p q z s t w i j : Nat) :=
  ∃ b, w≤(b+1)*(2*originHeightPair p q (2*s)) ∧
    OriginTrace p q z t ((w-1)/2) b (2*s) i j

theorem Prior.origin_large_power (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hz : 1<z) (hn : z≤n) (hc : ¬Nat.Prime z) (ht : IsPrime t)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hd : t^w∣requirement p q z) (hx : a (z-1)<(t^w)^s) :
    ∃ i j, OriginLargePower p q z s t w i j := by
  have hy := positive (by omega : 0<z-1)
  have hw : 0<w := by
    by_contra! he
    rw [show w=0 by omega,Nat.pow_zero,Nat.one_pow] at hx
    omega
  have hs : 0<s := by
    by_contra! he
    rw [show s=0 by omega,Nat.pow_zero] at hx
    omega
  have hm : 0<originHeightPair p q (2*s) := by
    unfold originHeightPair originSpan
    positivity
  obtain ⟨b,hv,he⟩ := origin_split_cost hw hm
  have hv' := ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (requirement_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large)
      (Nat.zero_lt_of_lt hz)).ne').mp hd
  have hh : a (z-1)<(t^((w-1)/2+1))^(2*s) := by
    rw [Nat.pow_mul,←Nat.pow_mul t]
    exact lt_of_lt_of_le hx (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) (by omega)) _)
  obtain ⟨i,j,hu⟩ := h.origin_trace_top hp hq hz hn hc ht ha hb hh
    (lt_of_lt_of_le hv hv')
  exact ⟨i,j,b,he,hu⟩

end A211384Rounding
#print axioms A211384Rounding.origin_split_cost
#print axioms A211384Rounding.Prior.origin_large_power
