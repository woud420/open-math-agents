import A211384SuperTripleChainBound

/-!
# Choosing the auxiliary prime and two odd bases
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform

open Finset
open scoped Topology

variable {K i j D : ℕ}

private def slice (n : ℕ) :=
  (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ 11 [MOD 12])

private noncomputable def mass (n : ℕ) := ∑ p ∈ slice n, Real.log p

theorem mod_cell (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ p, p.Prime ∧ p ≡ 11 [MOD 12] ∧ D*n<p ∧ p≤(D+1)*n := by
  have hu : Tendsto (fun n : ℕ => mass n / n) atTop (𝓝 (1/4:ℝ)) := by
    have hφ : Nat.totient 12 = 4 := by decide
    simpa [mass,slice,hφ,one_div,Function.comp_def] using
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (by decide : Nat.Coprime 11 12)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht (i : ℕ) (hi : 0 < i) : Tendsto (fun n : ℕ => i*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hi) tendsto_id
  have hx := (hu.comp (ht (D+1) (by omega))).const_mul ((D:ℝ)+1)
  have hy := (hu.comp (ht D hD)).const_mul (D:ℝ)
  filter_upwards [hy.eventually_lt hx (by linarith),eventually_gt_atTop 0] with n h hn
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  have hg : mass (D*n) < mass ((D+1)*n) := by
    have hn' : 0<(n:ℝ) := by positivity
    have hd' : 0<(D:ℝ) := by positivity
    field_simp at h
    linarith
  by_contra! h'
  have he : slice (D*n)=slice ((D+1)*n) := by
    ext p
    simp only [slice,mem_filter,mem_Ioc]
    constructor
    · exact fun ⟨⟨h₀,h₁⟩,h₂⟩ => ⟨⟨h₀,h₁.trans (Nat.mul_le_mul_right _ (by omega))⟩,h₂⟩
    rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩
    exact ⟨⟨h₀,le_of_not_gt fun h₄ => (h' p h₂ h₃ h₄).not_ge h₁⟩,h₂,h₃⟩
  unfold mass at hg
  rw [he] at hg
  exact hg.false


theorem sample_prime :
    ∀ᶠ r : ℕ in atTop, ∃ s, ¬2∣s ∧ Nat.Prime (2*s+1) ∧
      3*r≤4*s ∧ 2*s+1<2*r := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (mod_cell (show 0<10 by decide))
  filter_upwards [eventually_ge_atTop (6*n+100)] with r hr
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := hn (r/6) (by omega)
  change p%12=11%12 at h₁
  refine ⟨p/2,by omega,?_,by omega,by omega⟩
  rwa [show 2*(p/2)+1=p by omega]

theorem two_odd (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∃ t u, ¬2∣t ∧ ¬2∣u ∧
      q≤3*t ∧ 8*t≤3*q ∧ q≤3*u ∧ 8*u≤3*q ∧ (C<Q 2 t ∨ C<Q 2 u) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (above_two (C^2) 21 10 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (3*n+500)] with q hq
  let t := 2*((q+2)/6)+1
  let u := 2*((3*q-8)/16)+1
  have h₁ : n≤t ∧ t≤u ∧ u≤2*t ∧ 21*t≤10*(2*u) := by unfold t u;omega
  refine ⟨t,u,by unfold t;omega,by unfold u;omega,by unfold t;omega,
    by unfold t;omega,by unfold u;omega,by unfold u;omega,?_⟩
  by_contra! h
  apply (hn t h₁.1 (2*u) h₁.2.2.2).not_ge
  calc
    _ = Q 2 u*a u := (mul_Q ..).symm
    _ ≤ C*a (2*t) := Nat.mul_le_mul h.2 (increasing.monotone h₁.2.2.1)
    _ = C*(Q 2 t*a t) := by rw [mul_Q]
    _ ≤ C*(C*a t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.1)
    _ = _ := by ring

end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.sample_prime
#print axioms SuperGrowth.Triple.Uniform.two_odd
