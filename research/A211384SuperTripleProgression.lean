import A211384SuperTripleSampling
import A211384SuperTripleRatio

/-!
# Arbitrarily many auxiliary primes with rough half-predecessors
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
open Finset
open scoped Topology
variable {K i D L : ℕ}

private def slice (q n : ℕ) :=
  (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ q-1 [MOD q])

private noncomputable def mass (q n : ℕ) := ∑ p ∈ slice q n, Real.log p

theorem cell (hq : 0<q) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ p, p.Prime ∧ p ≡ q-1 [MOD q] ∧ D*n<p ∧ p≤(D+1)*n := by
  have : NeZero q := ⟨hq.ne'⟩
  have hc : Nat.Coprime (q-1) q := (Nat.coprime_self_sub_left hq).mpr (by simp)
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

theorem ap_block (hq : 0<q) (hD : 0<D) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ f i ≡ q-1 [MOD q] ∧ D*n < f i ∧ f i ≤ (D+K)*n := by
  have hf : ∀ᶠ n : ℕ in atTop, ∀ i : Fin K,
      ∃ p, p.Prime ∧ p ≡ q-1 [MOD q] ∧ (D+i.val)*n<p ∧ p≤(D+i.val+1)*n :=
    eventually_all.mpr fun i => cell hq (by omega)
  filter_upwards [hf] with n h
  choose f hp ho hl hu using h
  have hs : StrictMono f := by
    intro i j hij
    exact (hu i).trans_lt ((Nat.mul_le_mul_right n (show D+i.val+1≤D+j.val by omega)).trans_lt (hl j))
  exact ⟨⟨f,hs.injective⟩,fun i => ⟨hp i,ho i,
    (Nat.mul_le_mul_right n (by omega : D≤D+i.val)).trans_lt (hl i),
    (hu i).trans (Nat.mul_le_mul_right n (by omega))⟩⟩

def Rough (L s : ℕ) : Prop := ∀ u, 1<u → u∣s → L<u

private theorem rough_half (h : p ≡ 4*L.factorial-1 [MOD 4*L.factorial]) :
    2*(p/2)+1=p ∧ ¬2∣(p/2) ∧ Rough L (p/2) := by
  have h₀ := Nat.factorial_pos L
  have h₁ : 4*L.factorial ∣ p+1 := by
    have h₂ := h.add_right 1
    rw [Nat.sub_add_cancel (by omega)] at h₂
    exact (h₂.dvd_iff (dvd_refl ..)).mpr (dvd_refl ..)
  have h₃ : 4∣p+1 := (dvd_mul_right 4 _).trans h₁
  refine ⟨by omega,by omega,?_⟩
  intro u hu hd
  by_contra! h'
  have h₅ : 2*u ∣ p+1 :=
    (Nat.mul_dvd_mul_left 2 ((Nat.dvd_factorial (by omega : 0<u) h').trans
      (dvd_mul_left L.factorial 2))).trans (by rw [←mul_assoc];exact h₁)
  have h₆ : u∣(p/2)+1 := by
    rw [show p+1=2*(p/2+1) by omega] at h₅
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h₅
  have h₇ := Nat.dvd_sub h₆ hd
  rw [Nat.add_sub_cancel_left] at h₇
  exact (by omega : u≠1) (Nat.eq_one_of_dvd_one h₇)

theorem rough_block (hK : 0<K) (L : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ i, ¬2∣f i ∧
      Nat.Prime (2*f i+1) ∧ 3*r≤4*f i ∧ 2*f i+1<2*r ∧ Rough L (f i) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ap_block (show 0<4*L.factorial by positivity)
    (by omega : 0<10*K) K)
  filter_upwards [eventually_ge_atTop (6*K*(m+30))] with r hr
  let d := r/(6*K)
  have hd : m+30 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hl : r < 6*K*(d+1) := Nat.lt_mul_div_succ _ (by omega)
  have hu : 6*K*d ≤ r := Nat.mul_div_le ..
  rw [mul_add,mul_one,mul_assoc] at hl
  rw [mul_assoc] at hu
  have hk : 30*K ≤ K*d := by rw [mul_comm];exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨f,hf⟩ := hm d (by omega)
  have h₀ (i : Fin K) : 2*(f i/2)+1=f i ∧ ¬2∣(f i/2) ∧ Rough L (f i/2) ∧
      3*r ≤ 4*(f i/2) ∧ f i<2*r := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf i
    rw [mul_assoc] at h₃
    rw [show 10*K+K=11*K by omega,mul_assoc] at h₄
    obtain ⟨h₅,h₆,h₇⟩ := rough_half h₂
    exact ⟨h₅,h₆,h₇,by omega,by omega⟩
  have h₁ : Function.Injective (fun i => f i/2) := by
    intro i j hij
    apply f.injective
    have := (h₀ i).1
    have := (h₀ j).1
    change f i / 2 = f j / 2 at hij
    omega
  refine ⟨⟨_,h₁⟩,fun i => ?_⟩
  change ¬2∣(f i/2) ∧ _
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := h₀ i
  exact ⟨h₃,by simpa only [Function.Embedding.coeFn_mk,h₂] using (hf i).1,
    h₅,by simpa only [Function.Embedding.coeFn_mk,h₂] using h₆,h₄⟩

end Sampling
#print axioms SuperGrowth.Triple.Uniform.Sampling.rough_block
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.ap_block
