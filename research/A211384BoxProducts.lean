import A211384Super

/-!
# Product bounds at reciprocal scales

Choose a prime t just below p√q with t≡1 (mod q) and write t−1=qd.
The terms at t and d are coprime, so their product divides a(dt).
Consequently a(p(p−1)) exceeds products of the terms just below
p√q and p/√q, for every fixed positive integer q.
-/

namespace A211384BoxProducts
open Finset Filter Topology SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private noncomputable def band (q : ℕ) (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter fun t => t.Prime ∧ t ≡ 1 [MOD q]

private theorem regular {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ => (∑ t ∈ band q (c*p), Real.log t) / p)
      atTop (𝓝 (c * (q.totient : ℝ)⁻¹)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hg := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (show Nat.Coprime 1 q by simp)
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc
  apply ((hg.comp ht).const_mul c).congr
  intro p
  change c * ((∑ t ∈ band q (c*p), Real.log t) / (c*p)) = _
  rw [mul_div_assoc',mul_div_mul_left _ _ hc.ne']

theorem one_mod {q : ℕ} (hq : 0 < q) {c d : ℝ} (hc : 0 < c) (hd : c < d) :
    ∀ᶠ p : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ t ≡ 1 [MOD q] ∧
      c*p < t ∧ (t:ℝ) ≤ d*p := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg := (regular hq hc).eventually_lt (regular hq (hc.trans hd))
    (mul_lt_mul_of_pos_right hd (inv_pos.mpr hφ))
  filter_upwards [hg] with p hp
  have hsub : band q (c*p) ⊂ band q (d*p) := by
    refine ⟨filter_subset_filter _ (Ioc_subset_Ioc_right
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg _)))),?_⟩
    intro h
    have he := subset_antisymm h (filter_subset_filter _ (Ioc_subset_Ioc_right
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg _)))))
    rw [he] at hp
    exact lt_irrefl _ hp
  obtain ⟨t,ht,ht'⟩ := exists_of_ssubset hsub
  obtain ⟨ht,hpr,hr⟩ := mem_filter.mp ht
  obtain ⟨ht₀,ht₁⟩ := mem_Ioc.mp ht
  have hd₀ := hc.trans hd
  refine ⟨t,hpr,hr,?_,(Nat.le_floor_iff (by positivity)).mp ht₁⟩
  by_contra! he
  exact ht' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht₀,Nat.le_floor he⟩,hpr,hr⟩)

theorem edge {q u v D : ℕ} (hq : 0 < q) (hu : 0 < u) (huv : u < v) (hD : 0 < D) :
    ∀ᶠ p : ℕ in atTop, ∃ t d : ℕ, 3 ≤ t ∧ t.Prime ∧ t-1 = q*d ∧
      u*p ≤ D*(t-1) ∧ D*t ≤ v*p := by
  have h := one_mod hq (by positivity : 0 < (2*(u:ℝ)+1)/(2*(D:ℝ)))
    (show (2*(u:ℝ)+1)/(2*(D:ℝ)) < (v:ℝ)/D by
      have h₀ : (u:ℝ)+1 ≤ v := by exact_mod_cast huv
      field_simp
      linarith)
  filter_upwards [h,eventually_gt_atTop (2*D)] with p hp hp'
  obtain ⟨t,ht,hr,h₁,h₂⟩ := hp
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' ht.one_lt.le).mp hr.symm
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₂
  have h₁' : (2*u+1)*p < t*(2*D) := by exact_mod_cast h₁
  have h₂' : t*D ≤ v*p := by exact_mod_cast h₂
  rw [add_mul,mul_assoc,one_mul,mul_comm t,mul_assoc 2 D] at h₁'
  have h₀ := Nat.le_mul_of_pos_left p hu
  have ht₃ : 3 ≤ t := by
    by_contra! hh
    have := Nat.mul_le_mul_left D (show t ≤ 2 by omega)
    omega
  refine ⟨t,d,ht₃,ht,hd,?_,by rwa [mul_comm]⟩
  rw [Nat.mul_sub,mul_one]
  omega


theorem product_dvd {t d : ℕ} (ht : 3 ≤ t) (hp : t.Prime) (hd : d ∣ t-1) :
    a t * a d ∣ a (d*t) := by
  have h₁ : (a (t-1)).Coprime (a t) := by
    rw [OMA.A211384.prime_increment t ht hp,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  exact (h₁.of_dvd_left (term_dvd hd)).symm.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_right ..))

private theorem left {q D v p t d : ℕ}
    (hp : q*D^2 < p) (hv : v^2 < q*D^2)
    (hd : t-1 = q*d) (ht : D*t ≤ v*p) : d*t < p*(p-1) := by
  have hp₀ : 0 < p := by omega
  have hs := Nat.pow_le_pow_left ht 2
  rw [mul_pow,mul_pow] at hs
  have h₁ := Nat.mul_le_mul_right (p^2) (show v^2+1 ≤ q*D^2 by omega)
  rw [add_mul,one_mul] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_right hp hp₀
  have h₃ : D^2*t^2 < q*D^2*(p*(p-1)) := by
    rw [Nat.mul_sub p p,mul_one,Nat.mul_sub,← sq]
    rw [← sq] at h₂
    omega
  have h₄ : q*D^2*(d*t) ≤ D^2*t^2 := by
    rw [mul_comm q,mul_assoc,← mul_assoc q,← hd,sq t]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  exact Nat.lt_of_mul_lt_mul_left (h₄.trans_lt h₃)

theorem reciprocal {q u v D : ℕ} (hq : 0 < q) (hu : 0 < u) (huv : u < v)
    (hD : 0 < D) (hv : v^2 < q*D^2) :
    ∀ᶠ p : ℕ in atTop, ∀ i j : ℕ, D*i ≤ u*p → (D*q)*j ≤ u*p →
      a i * a j < a (p*(p-1)) := by
  filter_upwards [edge hq hu huv hD,eventually_gt_atTop (q*D^2)]
    with p he hp i j hi hj
  obtain ⟨t,d,ht,hpr,hd,hl,hb⟩ := he
  have h₀ := Nat.pos_of_mul_pos_left (show 0 < q*d by omega)
  have h₁ : i ≤ t-1 := Nat.le_of_mul_le_mul_left (hi.trans hl) hD
  rw [hd,← mul_assoc] at hl
  have h₂ : j ≤ d := Nat.le_of_mul_le_mul_left (hj.trans hl) (Nat.mul_pos hD hq)
  have h₃ := product_dvd ht hpr (show d ∣ t-1 by rw [hd]; exact dvd_mul_left ..)
  have h₄ : 0 < a (d*t) := (Nat.zero_le _).trans_lt (increasing (show 0 < d*t by positivity))
  exact (Nat.mul_le_mul (increasing.monotone (show i ≤ t by omega)) (increasing.monotone h₂)).trans_lt
    ((Nat.le_of_dvd h₄ h₃).trans_lt (increasing (left hp hv hd hb)))

theorem scaled {k u v D : ℕ} (hk : 0 < k) (hu : 0 < u) (huv : u < v)
    (hv : v < D) :
    ∀ᶠ p : ℕ in atTop, ∀ i j : ℕ, D*i ≤ k*(u*p) → D*(k*j) ≤ u*p →
      a i * a j < a (p*(p-1)) := by
  have hD : 0 < D := by omega
  have he := reciprocal (q:=k^2) (by positivity) (Nat.mul_pos hk hu)
    (Nat.mul_lt_mul_of_pos_left huv hk) hD
    (by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hv (by decide)) (by positivity))
  filter_upwards [he] with p hp i j hi hj
  apply hp i j (by rwa [mul_assoc])
  rw [show D*k^2*j = k*(D*(k*j)) by ring,mul_assoc]
  exact Nat.mul_le_mul_left k hj

end A211384BoxProducts
