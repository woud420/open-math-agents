import A211384BoxEffectiveBand

/-!
# Covering the last interval by prime crossings

For 2p < t ≤ 6p put q = floor(p²/t). Choose a dense prime band
[bp,(b+10⁻⁴)p] inside [120p,360p], and let m = floor(bp/(2t)).
Then the interval of length q at the first crossing is covered by
3m−1 subintervals of length h = floor(q/(3m−1))+1. Each is
contained in a crossing from the dense band.
-/

noncomputable section
namespace A211384Effective
open A211384Box

set_option maxHeartbeats 1800000

theorem cross {p t : ℕ} (ht : t.Prime) (hlt : p < t)
    (h₀ : 0 < p^2/t) (h₁ : p^2%t + p^2/t ≤ p) :
    Pair p t (p^2-(p^2%t+p^2/t)) (p^2-p^2%t) := by
  have h := Nat.div_add_mod (p^2) t
  have h₂ := Nat.le_mul_of_pos_left (p^2/t) ht.pos
  have hd : p^2-(p^2%t+p^2/t) = (t-1)*(p^2/t) := by
    rw [Nat.sub_mul,one_mul]
    omega
  have he : p^2-p^2%t = t*(p^2/t) := by omega
  exact ⟨ht,hlt,by rw [Nat.mul_sub,mul_one,← sq]; omega,by omega,by omega,
    by rw [hd]; exact dvd_mul_right ..,by rw [he]; exact dvd_mul_right ..⟩

theorem first {p : ℕ} (hp : Large p) :
    ∃ t r q : ℕ, 2*p<t ∧ t≤6*p ∧ p≤20*r ∧ 4*(r+q)≤3*p ∧ q=p^2/t ∧
      Pair p t (p^2-(r+q)) (p^2-r) := by
  obtain ⟨t,ht,ht₁,ht₂,hr₁,hr₂⟩ := first_prime hp
  have hp' := hp.size
  have hq₁ : 0<p^2/t := Nat.div_pos
    (ht₂.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))) ht.pos
  have hq₂ : 2*(p^2/t) ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ ht.pos
    have h := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (p^2) t)
    rw [mul_assoc]
    exact h.trans ((show 2*p^2=p*(2*p) by ring).le.trans (Nat.mul_le_mul_left _ ht₁.le))
  exact ⟨t,_,_,ht₁,ht₂,hr₁,by omega,rfl,cross ht (by omega) hq₁ (by omega)⟩

theorem grid {p t q : ℕ} {b : ℝ} (hp : Large p) (ht : 2*p<t) (ht' : t≤6*p)
    (hq : q=p^2/t) (hb : Dense p b) :
    ∃ m h : ℕ, 10≤m ∧ 2*(t:ℝ)*m≤b*p ∧ q≤h*(3*m-1) ∧ b*h≤81/100*p := by
  obtain ⟨hb,hb',_⟩ := hb
  have hp' := hp.size
  have hp₀ : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have ht₀ : (0:ℝ)<t := by exact_mod_cast (by omega : 0<t)
  let m := ⌊b*p/(2*t)⌋₊
  have hm : 10 ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hb hp₀.le,show (t:ℝ)≤6*p by exact_mod_cast ht']
  have hm₁ : 2*(t:ℝ)*m ≤ b*p :=
    (le_div_iff₀' (by positivity : (0:ℝ)<2*t)).mp (Nat.floor_le
      (by have : 0<b := by linarith
          positivity))
  have hm₂ : b*p ≤ ((m:ℝ)+1)*(2*t) := (div_lt_iff₀
    (by positivity : (0:ℝ)<2*t)).mp (Nat.lt_floor_add_one _ ) |>.le
  let C := 3*m-1
  let h := q/C+1
  have hc : 0<C := by unfold C;omega
  have hc' : (0:ℝ)<C := by exact_mod_cast hc
  have hm₃ : 5*((m:ℝ)+1) ≤ 2*C := by exact_mod_cast (show 5*(m+1) ≤ 2*C by unfold C;omega)
  have hq₀ : (t:ℝ)*q ≤ (p:ℝ)^2 := by rw [hq];exact_mod_cast Nat.mul_div_le (p^2) t
  have hq₁ : b*q ≤ 4/5*C*p := by
    apply le_of_mul_le_mul_right _ hp₀
    calc
      _ = b*p*q := by ring
      _ ≤ ((m:ℝ)+1)*(2*t)*q := mul_le_mul_of_nonneg_right hm₂ (Nat.cast_nonneg _)
      _ = ((m:ℝ)+1)*2*(t*q) := by ring
      _ ≤ ((m:ℝ)+1)*2*(p:ℝ)^2 := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hm₃ (sq_nonneg (p:ℝ))]
  refine ⟨m,h,hm,hm₁,?_,?_⟩
  · have h₁ := Nat.lt_mul_div_succ q hc
    change q ≤ (q/C+1)*C
    rw [mul_comm]
    exact h₁.le
  have hh : (h:ℝ) ≤ (q:ℝ)/C+1 := by
    unfold h
    rw [Nat.cast_add,Nat.cast_one]
    apply add_le_add_left
    exact (le_div_iff₀ hc').mpr (by exact_mod_cast Nat.div_mul_le_self q C)
  have hq₂ : b*((q:ℝ)/C) ≤ 4/5*p := by
    rw [←mul_div_assoc,div_le_iff₀ hc']
    linarith only [hq₁]
  have hp'' : (10:ℝ)^50 ≤ p := by exact_mod_cast hp'
  linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ b),hq₂,hb',hp'']

theorem length_bounds {p u : ℕ} {b : ℝ} (hp : Large p) (hb : Dense p b)
    (hl : b*p < (u:ℝ)) (hu : (u:ℝ) ≤ (b+1/10000)*p) :
    p<u ∧ 4*(p^2/u) ≤ p ∧ 99/100*(p:ℝ) ≤ b*(p^2/u:ℕ) := by
  obtain ⟨hb,hb',_⟩ := hb
  have hp₀ : (0:ℝ)<p := lt_of_lt_of_le (by norm_num) hp.bound
  have hp₁ := mul_le_mul_of_nonneg_right hb hp₀.le
  have hu₁ : 4*p ≤ u := by exact_mod_cast (by linarith only [hp₁,hp₀,hl] : 4*(p:ℝ) ≤ u)
  have hu₂ : 0<u := by have := hp.size;omega
  have hq : 4*(p^2/u) ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ hu₂
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self (p^2) u)).trans
      ((show 4*p^2=p*(4*p) by ring).le.trans (Nat.mul_le_mul_left _ hu₁))
  refine ⟨by omega,hq,?_⟩
  have hq₀ : (p:ℝ)^2 < u*(((p^2/u:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ (p^2) hu₂
  have hq₁ : (p:ℝ) ≤ (b+1/10000)*(((p^2/u:ℕ):ℝ)+1) := by
    apply le_of_mul_le_mul_left _ hp₀
    have h := hq₀.le.trans (mul_le_mul_of_nonneg_right hu (by positivity))
    linarith only [h]
  have hp' : (10:ℝ)^50 ≤ p := by exact_mod_cast hp.size
  linarith only [hq₁,hb',hp',show 4*((p^2/u:ℕ):ℝ) ≤ p by exact_mod_cast hq]

theorem cover_index {p t m h Y : ℕ} {b : ℝ} (hp : Large p) (hb : Dense p b)
    (hm : 2*(t:ℝ)*m ≤ b*p) (hh : b*h ≤ 81/100*p) (hl : p ≤ 20*Y) (hu : 4*Y ≤ 3*p) :
    ∃ u j k : ℕ, 2*t*m ≤ u ∧ Pair p u j k ∧ j ≤ p^2-(Y+h) ∧ p^2-Y ≤ k := by
  have hp₀ : (0:ℝ)<p := lt_of_lt_of_le (by norm_num) hp.bound
  let y := (Y:ℝ)/p
  have hy₁ : 1/20 ≤ y := (le_div_iff₀ hp₀).mpr
    (by linarith [show (p:ℝ)≤20*Y by exact_mod_cast hl])
  have hy₂ : y ≤ 3/4 := (div_le_iff₀ hp₀).mpr
    (by linarith [show 4*(Y:ℝ)≤3*p by exact_mod_cast hu])
  obtain ⟨u,hpr,h₁,h₂,h₃,h₄⟩ := hit hp hb hy₁ hy₂
  obtain ⟨hu₁,hu₂,hu₃⟩ := length_bounds hp hb h₁ h₂
  have he : y*p = Y := div_mul_cancel₀ _ hp₀.ne'
  have hr : p^2%u ≤ Y := by exact_mod_cast h₄.trans he.le
  have hb₀ : 0<b := by linarith [hb.1]
  have hq : 0<p^2/u := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,mul_zero] at hu₃
    linarith
  have hr' : Y+h ≤ p^2%u + p^2/u := by
    have ha : (Y:ℝ)-1/5000*p ≤ (p^2%u:ℕ) := by linarith only [he,h₃]
    have hb' := mul_le_mul_of_nonneg_right hb.2.1 hp₀.le
    have hc : (Y:ℝ)+h ≤ ((p^2%u:ℕ):ℝ)+(p^2/u:ℕ) := by
      apply le_of_mul_le_mul_left _ hb₀
      linarith only [mul_le_mul_of_nonneg_left ha hb₀.le,hh,hu₃,hb',hp₀]
    exact_mod_cast hc
  exact ⟨u,_,_,by exact_mod_cast hm.trans h₁.le,
    cross hpr hu₁ hq (by omega),by omega,by omega⟩

end A211384Effective
