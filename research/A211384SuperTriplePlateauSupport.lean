import A211384SuperTriplePlateauSpread

/-!
# Avoiding any fixed set of factors of earlier terms

On the larger argument select a prime t with v dividing t−1.
a(t) is coprime to a(v), so the full a(v)-supported divisor of
a(s) must fit into the recovered row, uniformly over s≤1.8p.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


namespace Support
open Finset PairWindow
open scoped Topology
variable {K i D L : ℕ}

private def slice (q n : ℕ) :=
  (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])

private noncomputable def mass (q n : ℕ) := ∑ p ∈ slice q n, Real.log p

theorem cell (hq : 0<q) (hD : 0 < D) :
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

variable {s v : ℕ}

theorem choose_prime (hv : 0<v) :
    ∀ᶠ x : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ 3 ≤ t ∧ x<t ∧ 10*t ≤ 11*x ∧ v ∣ t-1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cell hv (by decide : 0<20))
  filter_upwards [eventually_ge_atTop (20*N+500)] with x hx
  obtain ⟨t,ht,hm,hl,hu⟩ := hN (x/20+1) (by omega)
  exact ⟨t,ht,by omega,by omega,by omega,(Nat.modEq_iff_dvd' ht.one_lt.le).mp hm.symm⟩

theorem away (hn : 3 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (hv : Q 2 n = 2) (hw : 2 < Q 2 (n-1))
    (hl : n/p ≤ t) (hu : 10*t ≤ 11*(n/p)) (hs₀ : 0<s) (hs : 5*s ≤ 9*p)
    (hb : d ∣ a s) (hc : d.Coprime (a t)) :
    d ≤ 4*row n p := by
  have ht := (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos).trans_le hl
  have h₀ : s*t ≤ 2*n := by
    have := Nat.mul_le_mul hs hu
    nlinarith only [this,Nat.mul_div_cancel' hd,Nat.zero_le n]
  have h₁ := Nat.le_of_dvd (apos (Nat.mul_pos hs₀ ht))
    (hc.mul_dvd_of_dvd_of_dvd (hb.trans (term_dvd (dvd_mul_right s t)))
      (term_dvd (dvd_mul_left t s)))
  have h₂ := two_m hn hv hw
  rw [←(PairWindow.split hn hp hd).1,←mul_assoc] at h₂
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left d (increasing.monotone hl)).trans
    (h₁.trans ((increasing.monotone h₀).trans h₂)))
      (apos (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos))

theorem fixed_terms (h : 0<v) :
    ∀ᶠ x : ℕ in atTop, ∀ n p : ℕ, x = n/p → 3 ≤ n → p.Prime → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ s d i : ℕ, 0 < s → 5*s ≤ 9*p → d ∣ a s → d ∣ a v^i → d ≤ 4*row n p := by
  filter_upwards [choose_prime h] with x hx n p he hn hp hd hv hw s d i hs₀ hs hb hg
  obtain ⟨t,ht,ht₀,hl,hu,hdiv⟩ := hx
  have hc : (a (t-1)).Coprime (a t) := by
    rw [OMA.A211384.prime_increment t ht₀ ht]
    simp
  have hh := hc.of_dvd_left (term_dvd hdiv)
  subst x
  exact away hn hp hd hv hw hl.le hu hs₀ hs hb ((hh.pow_left i).of_dvd_left hg)


theorem every_power :
    ∀ᶠ x : ℕ in atTop, ∀ n p : ℕ, x = n/p → 3 ≤ n → p.Prime → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ s q i : ℕ, 0 < s → 5*s ≤ 9*p → q.Prime → q^i ∣ a s → q^i ≤ 4*row n p := by
  filter_upwards [choose_prime (by decide : 0<1)] with x hx n p he hn hp hd hv hw s q i hs₀ hs hq hg
  obtain ⟨t,ht,ht₀,hl,hu,_⟩ := hx
  have hc : (a (t-1)).Coprime (a t) := by
    rw [OMA.A211384.prime_increment t ht₀ ht]
    simp
  subst x
  by_cases hh : q ∣ a (t-1)
  · exact away hn hp hd hv hw hl.le hu hs₀ hs hg ((hc.of_dvd_left hh).pow_left i)
  exact away hn hp hd hv hw (by omega : n/p ≤ t-1) (by omega) hs₀ hs hg
    ((hq.coprime_iff_not_dvd.mpr hh).pow_left i)

theorem all_fixed (U : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ n p : ℕ, x = n/p → 3 ≤ n → p.Prime → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ s d i v : ℕ, 0 < s → 5*s ≤ 9*p → 0<v → v≤U → d ∣ a s → d ∣ a v^i →
        d ≤ 4*row n p := by
  filter_upwards [fixed_terms (Nat.factorial_pos U)] with x hx n p he hn hp hd hv hw
    s d i v hs₀ hs hv₀ hv₁ hb hg
  exact hx n p he hn hp hd hv hw s d i hs₀ hs hb
    (hg.trans (pow_dvd_pow_of_dvd (term_dvd (Nat.dvd_factorial hv₀ hv₁)) _))

end Support
end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.Support.fixed_terms
#print axioms SuperGrowth.Triple.Plateau.Support.every_power
#print axioms SuperGrowth.Triple.Plateau.Support.all_fixed
