import A211384WidePrimeBand

/-!
# Simple primes coming from strict multiples in every fixed prime band

If W=X, the earlier four-prime theorem excludes the large a(q)
alternative for all q≤Kp with K fixed. Every prescribed band
therefore has a positive weighted mass of primes q whose strict
multiples qj already supply a fourth of the log height of A.
-/

namespace A211384Wide
open A211384Box A211384Research Filter Finset Topology
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2000000

theorem band_cross {K p q : ℕ} (hk : 3≤K) (hp : K≤p)
    (hq : q∈inBand 2 K (1/(8*K)) (1/(4*K)) p) :
    q.Prime ∧ 2*p<q ∧ q≤K*p ∧ ∃ t : ℕ, 0<t ∧ t<p ∧ p*(p-1)≤(q-1)*t ∧ q*t<p^2 := by
  obtain ⟨hq₀,hl,hu⟩ := mem_filter.mp hq
  obtain ⟨hq',hq₁,hq₂⟩ := prime_mem (by norm_num : (0:ℝ)<2) hq₀
  have h₀ : 2*p<q := by exact_mod_cast hq₁
  have h₁ : q≤K*p := by exact_mod_cast hq₂
  let t := p^2/q
  have h₂ : 0<(q:ℝ) := by exact_mod_cast hq'.pos
  unfold frac at hl hu
  have h₃ : 0<p^2%q := by
    by_contra! h
    rw [show p^2%q=0 by omega,Nat.cast_zero,zero_div] at hl
    exact (not_lt_of_ge (by positivity)) hl
  have h₄ := Nat.mod_add_div (p^2) q
  change p^2%q+q*t=p^2 at h₄
  have h₅ : q*t<p^2 := by omega
  have h₆ : 2*t<p := by
    refine Nat.lt_of_mul_lt_mul_left (show p*(2*t)<p*p from ?_)
    rw [←mul_assoc,mul_comm p,←sq]
    exact (Nat.mul_le_mul_right t h₀.le).trans_lt h₅
  have h₇ : 0<t := (Nat.div_pos (h₁.trans (by rw [sq];gcongr)) hq'.pos)
  have h₈ : 4*(p^2%q)<p := by
    rw [div_lt_div_iff₀ h₂ (by positivity),one_mul] at hu
    have h₈' : (p^2%q)*(4*K)<q := by exact_mod_cast hu
    refine Nat.lt_of_mul_lt_mul_left (show K*(4*(p^2%q))<K*p from ?_)
    exact (show K*(4*(p^2%q))=(p^2%q)*(4*K) by ring).trans_lt (h₈'.trans_le h₁)
  refine ⟨hq',h₀,h₁,t,h₇,by omega,?_,h₅⟩
  rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]
  rw [sq] at h₄ h₈
  omega


theorem band_tail {K : ℕ} (hk : 3≤K) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ p : ℕ in atTop,
      let S := inBand 2 K (1/(8*K)) (1/(4*K)) p
      δ*p ≤ #S*Real.log (K*p) ∧
      ∀ e : ℕ, 22≤e → a (p^2)=a p^e → window p≤a p →
        ∀ q∈S, q.Prime ∧ 2*p<q ∧ q≤K*p ∧ ∃ t : ℕ, 0<t ∧ t<p ∧
          p*(p-1)≤(q-1)*t ∧ q*t<p^2 ∧ tailBranch p q t := by
  have hk₀ : 3≤(K:ℝ) := by exact_mod_cast hk
  obtain ⟨δ,hδ,hm⟩ := band_weight (by norm_num : (0:ℝ)<2)
    (by linarith : 2<(K:ℝ)) (by positivity : (0:ℝ)<1/(8*K))
    (show (1:ℝ)/(8*K)<1/(6*K) by gcongr;linarith)
    (show (1:ℝ)/(6*K)<1/(4*K) by gcongr;linarith)
    (by rw [div_lt_one (by positivity)];linarith)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop K,hm,retained,
    A211384Box.eventual_scale A211384Vaughan.prime_cancellation (by omega : 2≤K)]
    with p hp hm hr hscale
  let S := inBand 2 K (1/(8*K)) (1/(4*K)) p
  have hp₀ : 0<p := by omega
  constructor
  · have h₀ : (∑ t∈S, A211384Box.weight p t) ≤ ∑ _t∈S, Real.log (K*p)/p := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq',_,h₁,_⟩ := band_cross hk hp hq
      exact div_le_div_of_nonneg_right (Real.log_le_log
        (by exact_mod_cast hq'.pos) (by exact_mod_cast h₁)) (by positivity)
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc] at h₀
    exact (le_div_iff₀ (by positivity)).mp (hm.trans h₀)
  intro e he ha hw q hq
  obtain ⟨hq',h₀,h₁,t,ht,ht',hl,hu⟩ := band_cross hk hp hq
  have h₂ := hr e 1 (by omega) ha (by simpa using hw) q t (by omega) hq' ht
    (hl.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))) hu
  have h₃ : window p^4≤a (p^2) := by
    rw [ha]
    exact (Nat.pow_le_pow_left hw 4).trans (Nat.pow_le_pow_right
      (A211384BoxUpper.pos _ hp₀) (by omega))
  refine ⟨hq',h₀,h₁,t,ht,ht',hl,hu,?_⟩
  rcases crossing_cases (by omega) (by omega) hq' ht ht' hl hu h₃ h₂ with h|h
  · have h₄ := SuperGrowth.increasing.monotone h₁
    have h₅ := SuperGrowth.increasing (show p<q by omega)
    have h₆ := hscale.resolve_right (by unfold window at hw;omega)
    rw [sq] at h₆
    exact False.elim (h₆.not_ge (h.1.trans (Nat.mul_le_mul h₄ (by omega))))
  exact h

#print axioms band_cross
#print axioms band_tail
end A211384Wide
