import A211384TightExponential
import A211384TightAtReal

/-!
# The two reciprocal-phase estimates on bounded bands

Use K as the Vaughan cutoff and the length of the correlation block.
For a right factor in [bp/d,cp/d], a left factor of size d≤K²
in Type I or a spacing of size at most K in Type II is admissible
as soon as p≥10¹⁴K⁶. No dependence on the frequency remains in
the estimates for 1/2≤|h|≤1000.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Vaughan Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

structure Parameters (b c : ℝ) (p K : ℕ) (h : ℝ) : Prop where
  lower : 1 ≤ b
  upper : c ≤ 5
  small : b ≤ 10/3
  ratio : c ≤ 5*b/4
  ordered : b<c
  positive : 0<K
  size : 10^14*K^6 ≤ p
  frequency : 1/2 ≤ |h|
  maximum : |h| ≤ 1000

variable {b c : ℝ} {p K d e L R : ℕ} {h : ℝ}

theorem Parameters.hb (A : Parameters b c p K h) : 0<b :=
  zero_lt_one.trans_le A.lower

theorem Parameters.hc (A : Parameters b c p K h) : 0<c :=
  A.hb.trans A.ordered

theorem Parameters.hp (A : Parameters b c p K h) : 0<p :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos A.positive _)) A.size

theorem Parameters.hK (A : Parameters b c p K h) : (1:ℝ)≤K :=
  by exact_mod_cast A.positive

theorem Parameters.cut (A : Parameters b c p K h) : K ≤ ⌊b*p⌋₊ := by
  apply Nat.le_floor
  apply le_trans _ (le_mul_of_one_le_left (by positivity) A.lower)
  exact_mod_cast (Nat.le_self_pow (by decide : 6≠0) K).trans
    ((Nat.le_mul_of_pos_left (K^6) (by decide : 0<10^14)).trans A.size)

private theorem coefficient {M T : ℝ} (A : Parameters b c p K h) (hM : 0<M)
    (h₀ : 1 ≤ 50*T) (h₁ : T*K^2*4000 ≤ M) (h₂ : 4000*(K:ℝ)^2 ≤ M) :
    (T+1) * (1/(1/(900*K)) + 2*((1/(900*K))*((3/2)*M)^3/(T*M^2)+1)) ≤
      M/K := by
  have hT : 0<T := by linarith
  have hk := A.hK
  have hk₀ : 0<(K:ℝ) := by linarith
  have h₃ : (T+1)*(900*K+2)*K ≤ M/2 := by
    nlinarith only [h₁,h₂,mul_nonneg (by positivity : 0 < (T+1)*K).le
      (show 0≤(K:ℝ)-1 by linarith),sq_nonneg (K:ℝ),mul_nonneg hT.le (sq_nonneg (K:ℝ))]
  have h₄ : (T+1)*(3/2:ℝ)^3*2*M ≤ 450*T*M := by
    linarith only [mul_le_mul_of_nonneg_right h₀ hM.le, mul_pos hT hM]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₃ hT.le,h₄]

private theorem common {θ : ℝ} (A : Parameters b c p K h)
    (hd : 0<d) (hdp : 4*d ≤ p) (hL : ⌊b*p⌋₊/d + 1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d + 1)
    (h₀ : 1≤50*(|θ|/(b*p/d)^2))
    (h₁ : |θ|/(b*p/d)^2 * K^2 * 4000 ≤ b*p/d)
    (h₂ : 4000*(K:ℝ)^2 ≤ b*p/d) :
    ‖∑ m ∈ Ico L R, E (θ/m)‖ ≤ 4*p / ((d:ℝ)*K) := by
  have hb := A.hb
  have hp := A.hp
  have hk := A.positive
  have hM : 0<b*p/d := by positivity
  have ht : θ ≠ 0 := by intro h;rw [h] at h₀;norm_num at h₀
  have hU : (R:ℝ)≤(3/2)*(b*p/d) := by
    apply le_trans (by exact_mod_cast hR : (R:ℝ) ≤ ↑(⌊c*p⌋₊/d)+1)
    apply (add_le_add_left (Nat.cast_div_le (α:=ℝ)) 1).trans
    apply (add_le_add_left (div_le_div_of_nonneg_right (Nat.floor_le
      (mul_nonneg A.hc.le (Nat.cast_nonneg _))) (by positivity)) 1).trans
    field_simp
    have hd₁ : 4*(d:ℝ)≤p := by exact_mod_cast hdp
    linarith only [hd₁,mul_le_mul_of_nonneg_right A.ratio (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_right A.lower (Nat.cast_nonneg p)]
  apply (reciprocal (by positivity : 0 < 1/(900*(K:ℝ))) hM (by positivity)
    ht (lower_end hb hd hL) hU).trans
  have h := coefficient A hM h₀ h₁ h₂
  rw [div_mul_cancel₀ _ (by positivity)] at h
  apply h.trans
  rw [div_div]
  gcongr
  linarith [A.small]

theorem short_row (A : Parameters b c p K h) (hd : 0<d) (hd' : d≤K^2)
    (hL : ⌊b*p⌋₊/d+1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d+1) :
    ‖∑ m ∈ Ico L R, E (h * phase p (d*m))‖ ≤ 4*p / ((d:ℝ)*K) := by
  have hb := A.hb
  have hp := A.hp
  have hk := A.hK
  have hd₁ : (1:ℝ)≤d := by exact_mod_cast hd
  have hd₂ : (d:ℝ)≤(K:ℝ)^2 := by exact_mod_cast hd'
  have hp' : 10^14*(K:ℝ)^6 ≤ p := by exact_mod_cast A.size
  have hdp : 4*d ≤ p := (Nat.mul_le_mul (by decide : 4≤10^14)
    (hd'.trans (Nat.pow_le_pow_right A.positive (by decide : 2≤6)))).trans A.size
  have he : |h * (p:ℝ)^2 / d| / (b*p/d)^2 = |h| / b^2 * d := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0<(d:ℝ)),
      abs_of_nonneg (sq_nonneg (p:ℝ))]
    field_simp
  have h₁ : |h|/b^2 ≤ 1000 := by
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ A.lower)).trans A.maximum
  have h₂ : 1000*(K:ℝ)^2*(K:ℝ)^2*4000 ≤ b*p/d := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) A.lower)
    calc
      _ ≤ 1000*(K:ℝ)^2*K^2*4000*K^2 := by gcongr
      _ = 4000000*(K:ℝ)^6 := by ring
      _ ≤ 10^14*(K:ℝ)^6 := by gcongr;norm_num
      _ ≤ _ := hp'
  simp_rw [phase_mul]
  apply common A hd hdp hL hR
  · rw [he]
    have h₃ : 1 ≤ 50*(|h|/b^2) := by
      rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hb.le (A.small) 2
      linarith [A.frequency]
    rw [←mul_assoc]
    exact h₃.trans (le_mul_of_one_le_right (by positivity) hd₁)
  · rw [he]
    exact le_trans (by gcongr) h₂
  · calc
      _ ≤ 4000*(K:ℝ)^2*K^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk)
      _ ≤ _ := by linarith [show 0≤(K:ℝ)^2*K^2 by positivity]


theorem long_row (A : Parameters b c p K h) (hd : K ≤ d) (hde : d<e) (hed : e≤d+K)
    (he : (e:ℝ)^2 ≤ 5*p)
    (hL : ⌊b*p⌋₊/d+1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d+1) :
    ‖∑ m ∈ Ico L R, E (h * phase p (d*m)) * conj (E (h * phase p (e*m)))‖ ≤
      4*p / ((d:ℝ)*K) := by
  have hb := A.hb
  have hp := A.hp
  have hk := A.hK
  have hk₀ := A.positive
  have hd' := hk₀.trans_le hd
  have he' := hd'.trans hde
  have hp' : 10^14*(K:ℝ)^6 ≤ p := by exact_mod_cast A.size
  have hp₀ : (80:ℝ) ≤ p := by linarith [one_le_pow₀ (n:=6) hk]
  have hd₁ : (d:ℝ)^2 ≤ 5*p := (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hde.le : (d:ℝ) ≤ e) _).trans he
  have hdp : 4*d ≤ p := by
    exact_mod_cast le_of_pow_le_pow_left₀ (a:=4*(d:ℝ)) (n:=2) (by decide)
      (by positivity : 0 ≤ (p:ℝ)) (by nlinarith)
  have he₁ : 1/2 ≤ ((e:ℝ)-d)*d/e := by
    have h : (1:ℝ) ≤ e-d := by
      rw [le_sub_iff_add_le];exact_mod_cast (show 1+d≤e by omega)
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) h)
    linarith [show (e:ℝ)≤d+d by exact_mod_cast (show e≤d+d by omega)]
  have he₂ : ((e:ℝ)-d)*d/e ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul (sub_le_iff_le_add'.mpr (by exact_mod_cast hed)) (by exact_mod_cast hde.le)
      (by positivity) (by positivity)
  have he₃ : |difference h p d e| / (b*p/d)^2 =
      |h| / b^2 * (((e:ℝ)-d)*d/e) := by
    have h₁ : 0 < (e:ℝ)-d := sub_pos.mpr (by exact_mod_cast hde)
    unfold difference
    rw [abs_div,abs_mul,abs_mul,abs_of_pos h₁,
      abs_of_pos (by positivity : (0:ℝ)<d*e),abs_of_nonneg (sq_nonneg (p:ℝ))]
    field_simp
  have h₁ : |h|/b^2 ≤ 1000 := by
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ A.lower)).trans A.maximum
  have h₂ : 1000*(K:ℝ)*K^2*4000 ≤ b*p/d := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) A.lower)
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    calc
      _ = 16000000000000*(K:ℝ)^6*(d:ℝ)^2 := by ring
      _ ≤ (16000000000000*(K:ℝ)^6)*(5*p) := by gcongr
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) p),
          show 0≤(K:ℝ)^6*p by positivity]
  simp_rw [cross_phase h _ _ hd' hde]
  apply common A hd' hdp hL hR
  · rw [he₃,←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left he₁ (by positivity))
    rw [← mul_div_assoc 50]
    have h₃ : 2 ≤ 50*|h|/b^2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hb.le (A.small) 2
      linarith [A.frequency]
    linarith
  · rw [he₃]
    exact le_trans (by gcongr) h₂
  · calc
      _ ≤ 4000*(K:ℝ)^2*K := le_mul_of_one_le_right (by positivity) hk
      _ ≤ _ := by linarith [show 0≤(K:ℝ)^2*K by positivity]

end A211384Tight
