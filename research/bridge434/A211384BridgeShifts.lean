import A211384BridgeEarly
import A211384SixthRays
import A211384SixthShiftResidue

/-!
# Separation and earlier congruences for exceptional multipliers

All reduced ratios of bounded height disappear. Bounded linear
shifts have large radical and restrict both earlier sequence terms.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 1800000

theorem Early.tends (b : ℝ) :
    ∀ᶠ p : ℕ in atTop, ∀ H : ℕ, Early p H → b ≤ L H := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (1000*b/332)),eventually_ge_atTop 1]
    with p ht hp H he
  change 1000*b/332 ≤ L p at ht
  linarith only [ht,he.lower,lmono hp (increasing.id_le p)]

theorem Early.above (N : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ H : ℕ, Early p H → N < H := by
  filter_upwards [Early.tends (L N+1)] with p h H he
  obtain ⟨_,_,_,_,_,s⟩ := he.twist
  by_contra! hn
  linarith only [h H he,lmono (Nat.lt_trans Nat.zero_lt_one s.hh) hn]

theorem Early.separation (T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q H J : ℕ, Early p H → Early q J → H ≤ J →
      p=q ∨ T < J / (H.gcd J) := by
  filter_upwards [Early.above 3, Early.tends (100*L (12*T)),
    Early.tends (heightThreshold (1/(100*T)) : ℝ)] with p h₀ h₁ h₂ q H J he hf h
  rcases eq_or_lt_of_le h with h|h
  · subst J
    exact .inl (he.unique hf)
  obtain ⟨_,_,_,_,_,s⟩ := he.twist
  obtain ⟨_,_,_,_,_,t⟩ := hf.twist
  exact .inr (s.reduced_gap t (h₀ H he) h (h₁ H he) (h₂ H he))

theorem Early.shifts (T : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ H : ℕ, Early p H →
      ∀ n m : ℕ, 0 < n → 0 < m → n ≤ T → m ≤ T →
        197*L H < 100*L (radical ((m*H-n)*(m*H+n))) ∧
        (n ≠ m →
          36*L (((a (p-1)*H+1)*(a p*H+1)).gcd ((m*H-n)*(m*H+n))) < L H ∧
          ∀ y q : ℕ, y=a p ∨ y=a (p-1) →
            (q ∣ m*H+n ∧ n*y ≡ m [MOD q]) ∨ (q ∣ m*H-n ∧ q ∣ n*y+m) →
            q^34 < H) := by
  filter_upwards [Early.above ((2*T)^(2*T+4)),Early.tends (1000*L (10*T^4)),
    Early.tends (heightThreshold (1/(10000*T)) : ℝ),eventually_ge_atTop 3]
    with p h₀ h₁ h₂ hp₀ hp H he n m hn hm hn' hm'
  obtain ⟨_,_,_,_,_,s⟩ := he.twist
  have h := he.lower
  have hh := h₀ H he
  have hl := h₁ H he
  have ht := h₂ H he
  refine ⟨(s.shift_combined hn hm hn' hm' hh hl ht he.upper h).2.2,?_⟩
  intro hne
  have hx : a (p-1)=a p-1 := by
    have := OMA.A211384.prime_increment p hp₀ hp
    omega
  rw [hx]
  refine ⟨s.shift_gcd hn hm hn' hm' hne hh hl ht he.upper h,?_⟩
  intro y q hy hd
  exact s.shift_residue hn hm hn' hm' hne hh hl ht he.upper h hy hd

#print axioms Early.above
#print axioms Early.separation
#print axioms Early.shifts

end A211384Bridge
