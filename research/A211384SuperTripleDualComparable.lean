import A211384SuperTripleDualHalf

/-!
# Product growth for all pairs of comparable size

For p≤q≤Kp, approximate q/p by k=⌊7q/(5p)⌋. For a prime t slightly
above 7 max(q,kp)/6 in the class 1 modulo k, the coprime product at
t and (t−1)/k fits below 2pq. Neither p nor q must be prime.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter Finset
open scoped Topology
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {m n u v p q t s D K C z k : ℕ}

private def slice (q n : ℕ) :=
  (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])

private noncomputable def mass (q n : ℕ) := ∑ p ∈ slice q n, Real.log p

private theorem cell (hq : 0<q) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ p, p.Prime ∧ p ≡ 1 [MOD q] ∧ D*n<p ∧ p≤(D+1)*n := by
  have : NeZero q := ⟨hq.ne'⟩
  have hc : Nat.Coprime (1) q := Nat.coprime_one_left _
  have hφ : 0<(Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hu : Tendsto (fun n : ℕ => mass q n / n) atTop (𝓝 (Nat.totient q : ℝ)⁻¹) := by
    simpa [mass,slice,Function.comp_def] using
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hc).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht (i : ℕ) (hi : 0 < i) : Tendsto (fun n : ℕ => i*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hi) tendsto_id
  have hx := (hu.comp (ht (D+1) (by omega))).const_mul ((D:ℝ)+1)
  have hy := (hu.comp (ht D hD)).const_mul (D:ℝ)
  filter_upwards [hy.eventually_lt hx (by linarith [inv_pos.mpr hφ]),eventually_gt_atTop 0] with n h hn
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  have hg : mass q (D*n) < mass q ((D+1)*n) := by
    have hn' : 0<(n:ℝ) := by positivity
    have hd' : 0<(D:ℝ) := by positivity
    field_simp at h
    linarith
  by_contra! h'
  have he : slice q (D*n)=slice q ((D+1)*n) := by
    ext p
    simp only [slice,mem_filter,mem_Ioc]
    constructor
    · exact fun ⟨⟨h₀,h₁⟩,h₂⟩ => ⟨⟨h₀,h₁.trans (Nat.mul_le_mul_right _ (by omega))⟩,h₂⟩
    rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩
    exact ⟨⟨h₀,le_of_not_gt fun h₄ => (h' p h₂ h₃ h₄).not_ge h₁⟩,h₂,h₃⟩
  unfold mass at hg
  rw [he] at hg
  exact hg.false

private theorem uniform_cell (K : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ k : ℕ, 0<k → k≤2*K →
      ∃ t, t.Prime ∧ k∣t-1 ∧ 7*z<6*(t-1) ∧ 100*t ≤ 118*z := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ k : Fin (2*K+1), 0<k.val →
      ∃ p, p.Prime ∧ p ≡ 1 [MOD k.val] ∧ 1171*m<p ∧ p≤1172*m := by
    apply eventually_all.mpr
    intro k
    by_cases hk : 0<k.val
    · filter_upwards [cell hk (by decide : 0<1171)] with m h _
      exact h
    exact Eventually.of_forall fun _ h => (hk h).elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (1000*(N+1000))] with z hz k hk hu
  obtain ⟨t,hp,ht,hl,hh⟩ := hN (z/1000) (by omega) ⟨k,by omega⟩ hk
  have ht' : t ≡ 1 [MOD k] := ht
  exact ⟨t,hp,(Nat.modEq_iff_dvd' (by omega : 1≤t)).mp ht'.symm,by omega,by omega⟩

theorem approximate (hp : 0<p) (ho : p≤q) (hu : q≤K*p) :
    ∃ k z : ℕ, 0<k ∧ k≤2*K ∧ q≤z ∧ k*p≤z ∧ 7*z^2 ≤ 10*k*(p*q) := by
  let k := 7*q/(5*p)
  have h₁ : k*(5*p) ≤ 7*q := Nat.div_mul_le_self ..
  have h₂ : 7*q < (k+1)*(5*p) := by
    rw [mul_comm (k+1)]
    exact Nat.lt_mul_div_succ _ (by omega : 0<5*p)
  have hk : 0<k := by
    by_contra! hh
    rw [show k=0 from Nat.eq_zero_of_le_zero hh,zero_add,one_mul] at h₂
    omega
  have hk' : k≤2*K := by
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith only [h₁,hu,Nat.zero_le q]
  rcases le_total (k*p) q with h|h
  · refine ⟨k,q,hk,hk',le_rfl,h,?_⟩
    have h₀ := Nat.le_mul_of_pos_left p hk
    have h₃ : 7*q ≤ 10*(k*p) := by nlinarith only [h₂,h₀]
    nlinarith only [Nat.mul_le_mul_right q h₃]
  refine ⟨k,k*p,hk,hk',h,le_rfl,?_⟩
  nlinarith only [Nat.mul_le_mul_right (k*p) h₁, Nat.zero_le (k*(p*q))]

theorem comparable (K : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p≤q → q≤K*p →
      a (7*p/6)*a (7*q/6) < a (2*(p*q)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_cell K)
  filter_upwards [eventually_ge_atTop (N+3)] with p hp q ho hu
  obtain ⟨k,z,hk,hk',hz,hz',hf⟩ := approximate (by omega) ho hu
  obtain ⟨t,ht,⟨s,hs⟩,hl,hh⟩ := hN z (by omega) k hk hk'
  have ht₀ : 3≤t := by omega
  have h₁ : t*s≤2*(p*q) := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have h₂ := Nat.mul_le_mul_left t (show k*s≤t by omega)
    nlinarith only [h₂,Nat.pow_le_pow_left hh 2,hf,Nat.zero_le (z^2)]
  have h₃ : 7*p/6<s := by
    have h₄ : 7*p<6*s := by
      apply Nat.lt_of_mul_lt_mul_left (a:=k)
      rw [mul_left_comm,mul_left_comm k 6,←hs]
      omega
    omega
  exact (Nat.mul_lt_mul_of_pos_right (increasing h₃) (apos (by omega : 0<7*q/6))).trans_le
    ((Nat.mul_le_mul_left _ (increasing.monotone (by omega : 7*q/6≤t))).trans
      (by rw [mul_comm];exact consecutive ht₀ ht ⟨k,by rw [hs,mul_comm k]⟩ h₁))

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.comparable
