import A211384TightExponential
import A211384TightAtReal

/-!
# The two reciprocal-phase estimates on bounded bands

The correlation block has length K and the Vaughan cutoff is 30K.
For a right factor in [bp/d,cp/d], a left factor of size d≤(30K)²
in Type I or a spacing of size at most K in Type II is admissible
as soon as p≥10¹³K⁶. No dependence on the frequency remains in
the estimates for 9/10≤|h|≤340.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Vaughan Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

structure Parameters (b c : ℝ) (p K : ℕ) (h : ℝ) : Prop where
  left : 4/3 ≤ b
  upper : c ≤ 5
  small : b ≤ 10/3
  ratio : c ≤ 5*b/4
  ordered : b<c
  long : 10^6≤K
  size : 10^13*K^6 ≤ p
  frequency : 9/10 ≤ |h|
  maximum : |h| ≤ 340

variable {b c : ℝ} {p K d e L R : ℕ} {h : ℝ}

theorem Parameters.lower (A : Parameters b c p K h) : 1≤b := by linarith [A.left]

theorem Parameters.positive (A : Parameters b c p K h) : 0<K := by linarith [A.long]

theorem Parameters.hb (A : Parameters b c p K h) : 0<b :=
  zero_lt_one.trans_le A.lower

theorem Parameters.hc (A : Parameters b c p K h) : 0<c :=
  A.hb.trans A.ordered

theorem Parameters.hp (A : Parameters b c p K h) : 0<p :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos A.positive _)) A.size

theorem Parameters.hK (A : Parameters b c p K h) : (1:ℝ)≤K :=
  by exact_mod_cast A.positive

theorem Parameters.cut (A : Parameters b c p K h) : 30*K ≤ ⌊b*p⌋₊ := by
  apply Nat.le_floor
  apply le_trans _ (le_mul_of_one_le_left (by positivity) A.lower)
  exact_mod_cast (Nat.mul_le_mul (by decide : 30 ≤ 10^13)
    (Nat.le_self_pow (by decide : 6≠0) K)).trans A.size

private theorem coefficient {M T : ℝ} (A : Parameters b c p K h) (hM : 0<M)
    (h₀ : 1 ≤ 25*T) (h₁ : T*K^2*6500 ≤ M) (h₂ : 10^11*(K:ℝ)^2 ≤ M) :
    ∃ d : ℝ, 0<d ∧
      (T+1) * (1/d + 2*(d*((13/10)*M)^3/(T*M^2)+1)) ≤ M/(16*K) := by
  have hT : 0<T := by linarith
  have hk := A.hK
  have hk₀ := A.positive
  have hs (x : ℝ) (hx : 0<x)
      (h₃ : (T+1)*(x*K+2)*K ≤ M/32)
      (h₄ : (T+1)*(13/10:ℝ)^3*2*M ≤ x*T*M/32) :
      (T+1) * (1/(1/(x*K)) + 2*((1/(x*K))*((13/10)*M)^3/(T*M^2)+1)) ≤
        M/(16*K) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0≤x*T),h₄]
  have he := mul_nonneg (by positivity : 0 < (T+1)*K).le
    (show 0≤(K:ℝ)-1 by linarith)
  rcases le_or_gt 10 T with hh|hh
  · refine ⟨1/(160*K),by positivity,hs 160 (by norm_num) ?_ ?_⟩
    · nlinarith only [h₁,h₂,he,sq_nonneg (K:ℝ),mul_nonneg hT.le (sq_nonneg (K:ℝ))]
    linarith only [mul_le_mul_of_nonneg_right hh hM.le,mul_pos hT hM]
  refine ⟨1/(4000*K),by positivity,hs 4000 (by norm_num) ?_ ?_⟩
  · nlinarith only [h₂,he,sq_nonneg (K:ℝ),mul_le_mul_of_nonneg_right hh.le (sq_nonneg (K:ℝ))]
  linarith only [mul_le_mul_of_nonneg_right h₀ hM.le, mul_pos hT hM]

private theorem common {θ : ℝ} (A : Parameters b c p K h)
    (hd : 0<d) (hdp : 1000*d ≤ p) (hL : ⌊b*p⌋₊/d + 1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d + 1)
    (h₀ : 1≤25*(|θ|/(b*p/d)^2))
    (h₁ : |θ|/(b*p/d)^2 * K^2 * 6500 ≤ b*p/d)
    (h₂ : 10^11*(K:ℝ)^2 ≤ b*p/d) :
    ‖∑ m ∈ Ico L R, E (θ/m)‖ ≤ (b/16)*p / ((d:ℝ)*K) := by
  have hb := A.hb
  have hp := A.hp
  have hk := A.positive
  have hM : 0<b*p/d := by positivity
  have ht : θ ≠ 0 := by intro h;rw [h] at h₀;norm_num at h₀
  have hU : (R:ℝ)≤(13/10)*(b*p/d) := by
    apply le_trans (by exact_mod_cast hR : (R:ℝ) ≤ ↑(⌊c*p⌋₊/d)+1)
    apply (add_le_add_left (Nat.cast_div_le (α:=ℝ)) 1).trans
    apply (add_le_add_left (div_le_div_of_nonneg_right (Nat.floor_le
      (mul_nonneg A.hc.le (Nat.cast_nonneg _))) (by positivity)) 1).trans
    field_simp
    have hd₁ : 1000*(d:ℝ)≤p := by exact_mod_cast hdp
    linarith only [hd₁,mul_le_mul_of_nonneg_right A.ratio (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_right A.lower (Nat.cast_nonneg p)]
  obtain ⟨x,hx,h⟩ := coefficient A hM h₀ h₁ h₂
  apply (reciprocal hx hM (by positivity) ht (lower_end hb hd hL) hU).trans
  rw [div_mul_cancel₀ _ (by positivity)] at h
  exact h.trans (le_of_eq (by ring))

theorem short_row (A : Parameters b c p K h) (hd : 0<d) (hd' : d≤(30*K)^2)
    (hL : ⌊b*p⌋₊/d+1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d+1) :
    ‖∑ m ∈ Ico L R, E (h * phase p (d*m))‖ ≤ (b/16)*p / ((d:ℝ)*K) := by
  have hb := A.hb
  have hp := A.hp
  have hk := A.hK
  have hd₁ : (1:ℝ)≤d := by exact_mod_cast hd
  have hd₂ : (d:ℝ)≤(30*(K:ℝ))^2 := by exact_mod_cast hd'
  have hp' : 10^13*(K:ℝ)^6 ≤ p := by exact_mod_cast A.size
  have hdp : 1000*d ≤ p := by
    have h := Nat.mul_le_mul_left 1000 hd'
    rw [mul_pow,← mul_assoc] at h
    exact h.trans ((Nat.mul_le_mul (by decide : 1000*30^2 ≤ 10^13)
      (Nat.pow_le_pow_right A.positive (by decide : 2≤6))).trans A.size)
  have he : |h * (p:ℝ)^2 / d| / (b*p/d)^2 = |h| / b^2 * d := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0<(d:ℝ)),
      abs_of_nonneg (sq_nonneg (p:ℝ))]
    field_simp
  have h₁ : |h|/b^2 ≤ 200 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [A.maximum,A.left]
  have hd₃ : (K:ℝ)^2*(30*K)^2*10^7 ≤ b*p/d := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) A.lower)
    calc
      _ ≤ (K:ℝ)^2*(30*K)^2*10^7*(30*K)^2 := by gcongr
      _ = 8100000000000*(K:ℝ)^6 := by ring
      _ ≤ 10^13*(K:ℝ)^6 := by gcongr;norm_num
      _ ≤ _ := hp'
  simp_rw [phase_mul]
  apply common A hd hdp hL hR
  · rw [he]
    have h₃ : 1 ≤ 25*(|h|/b^2) := by
      rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hb.le (A.small) 2
      linarith [A.frequency]
    rw [←mul_assoc]
    exact h₃.trans (le_mul_of_one_le_right (by positivity) hd₁)
  · rw [he]
    have hco := mul_le_mul h₁ hd₂ (by positivity) (by norm_num)
    linarith only [hd₃,mul_le_mul_of_nonneg_right hco (sq_nonneg (K:ℝ)),
      show 0≤(K:ℝ)^4 by positivity]
  · have hk' : (10:ℝ)^6 ≤ K := by exact_mod_cast A.long
    have hki := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk' 2)
      (sq_nonneg (K:ℝ))
    linarith only [hd₃,hki,sq_nonneg (K:ℝ)]


theorem long_row (A : Parameters b c p K h) (hd : K ≤ d) (hde : d<e) (hed : e≤d+K)
    (he : (e:ℝ)^2 ≤ 5*p)
    (hL : ⌊b*p⌋₊/d+1 ≤ L) (hR : R ≤ ⌊c*p⌋₊/d+1) :
    ‖∑ m ∈ Ico L R, E (h * phase p (d*m)) * conj (E (h * phase p (e*m)))‖ ≤
      (b/16)*p / ((d:ℝ)*K) := by
  have hb := A.hb
  have hp := A.hp
  have hk := A.hK
  have hk₀ := A.positive
  have hd' := hk₀.trans_le hd
  have he' := hd'.trans hde
  have hp' : 10^13*(K:ℝ)^6 ≤ p := by exact_mod_cast A.size
  have hp₀ : (5000000:ℝ) ≤ p := by linarith [one_le_pow₀ (n:=6) hk]
  have hd₁ : (d:ℝ)^2 ≤ 5*p := (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hde.le : (d:ℝ) ≤ e) _).trans he
  have hdp : 1000*d ≤ p := by
    exact_mod_cast le_of_pow_le_pow_left₀ (a:=1000*(d:ℝ)) (n:=2) (by decide)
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
  have h₁ : |h|/b^2 ≤ 200 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [A.maximum,A.left]
  have h₂ : 200*(K:ℝ)*K^2*6500 ≤ b*p/d := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) A.lower)
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    calc
      _ = 1690000000000*(K:ℝ)^6*(d:ℝ)^2 := by ring
      _ ≤ (1690000000000*(K:ℝ)^6)*(5*p) := by gcongr
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) p),
          show 0≤(K:ℝ)^6*p by positivity]
  simp_rw [cross_phase h _ _ hd' hde]
  apply common A hd' hdp hL hR
  · rw [he₃,←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left he₁ (by positivity))
    rw [← mul_div_assoc 25]
    have h₃ : 2 ≤ 25*|h|/b^2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hb.le (A.small) 2
      linarith [A.frequency]
    linarith
  · rw [he₃]
    exact le_trans (by gcongr) h₂
  · have hk' : (10:ℝ)^6 ≤ K := by exact_mod_cast A.long
    linarith only [h₂,mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ)),sq_nonneg (K:ℝ)]

end A211384Tight
