import A211384TightBand

/-!
# Three covering intervals in one narrow band

Let q=p²/t. The first reverse crossing has length ⌊q⌋ and right
endpoint at offset r between 0.06q and 0.10q from p². In a band of
relative width 1/50 starting between 2t and 2.46t we can prescribe
the other offsets to within 0.03q. The covering lengths lie between
0.399q and 0.5q. Three overlapping intervals therefore suffice.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Effective
set_option maxHeartbeats 2000000

variable {p t : ℕ} {b : ℝ}

private def Dense (p : ℕ) (a b : ℝ) :=
  2*a ≤ b ∧ b+a/26 ≤ 5*a/2 ∧ 1/250 ≤ W b (b+a/26) p

private theorem dense (hp : Large p) {a : ℝ} (ha : 4/3 ≤ a) :
    ∃ b : ℝ, Dense p a b := by
  by_contra! h
  let B (i : ℕ) := 2*a+i*(a/26)
  let Z (b : ℝ) := Chebyshev.theta (b*p)/p
  have he {b c : ℝ} (hc : b<c) : W b c p = Z c - Z b := by
    unfold Z
    rw [mass_eq hc,sub_div]
  have hu (i : ℕ) (hi : i≤13) : Z (B i) ≤ Z (2*a)+i/250 := by
    induction i with
    | zero => simp [B]
    | succ i ih =>
      have h₀ : (i:ℝ)+1 ≤ 13 := by exact_mod_cast hi
      have h₁ : B (i+1) = B i + a/26 := by unfold B;push_cast;ring
      have h₂ : W (B i) (B i+a/26) p < 1/250 := by
        by_contra! hn
        apply h (B i)
        refine ⟨?_,?_,hn⟩
        · unfold B
          have ha₀ : 0<a := by linarith
          exact le_add_of_nonneg_right (by positivity)
        unfold B
        nlinarith
      rw [he (by linarith)] at h₂
      rw [h₁,Nat.cast_add,Nat.cast_one]
      linarith only [h₂,ih (by omega)]
  have h₁ := hu 13 (le_refl _)
  have h₂ := Cheb.broad (show 1≤2*a by linarith) hp.bound
  rw [he (by linarith), show (5:ℝ)*(2*a)/4=5*a/2 by ring] at h₂
  rw [show B 13=5*a/2 by unfold B;push_cast;ring] at h₁
  push_cast at h₁
  linarith

private theorem selected (hp : Large p) {a : ℝ} (ha : 4/3 ≤ a) (ha' : a ≤ 5/3)
    (h : Dense p a b) {x : ℝ} (hx : 1/30 ≤ x) (hx' : x ≤ 3/4) :
    ∃ u : ℕ, u.Prime ∧ (2*a)*p ≤ u ∧ (u:ℝ) ≤ 5*a/2*p ∧
      (x-1/80)*p ≤ a*(p^2%u:ℕ) ∧ a*(p^2%u:ℕ) ≤ (x+1/40)*p := by
  obtain ⟨hb,hb',hw⟩ := h
  have h₀ : 1≤b := by linarith
  have h₁ : 1<a*b := by nlinarith
  have h₂ : a*b≤7 := by nlinarith
  have h₃ : 0<a := by linarith
  have h₄ : 0<b := by linarith
  have h₅ : 1/1000 < x/(a*b) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have h₆ : x/(a*b)+1/1000<1 := by
    rw [←lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨u,hu,hl,hr⟩ := hit h₀ (by linarith : b<b+a/26)
    (by linarith) hp hw h₅ h₆
  obtain ⟨hpr,h₇,h₈⟩ := prime_mem h₄ hu
  have hu₀ : (0:ℝ)<u := by exact_mod_cast hpr.pos
  have hp₀ := hp.pos
  unfold frac at hl hr
  rw [lt_div_iff₀ hu₀] at hl
  rw [div_lt_iff₀ hu₀] at hr
  have he : a*(x/(a*b))*b=x := by field_simp
  refine ⟨u,hpr,(mul_le_mul_of_nonneg_right hb hp₀.le).trans h₇.le,
    h₈.trans (mul_le_mul_of_nonneg_right hb' hp₀.le),?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl.le h₃.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₇.le (sub_nonneg.mpr h₅.le)) h₃.le)
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hp₀.le
  have h₉ : (u:ℝ) ≤ (51/50)*b*p := by
    apply h₈.trans (mul_le_mul_of_nonneg_right (by linarith) hp₀.le)
  apply le_trans (mul_le_mul_of_nonneg_left hr.le h₃.le)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₉ (by linarith)) h₃.le)
  rw [←mul_assoc,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hp₀.le


private theorem range_cover {u : ℕ} (hp : Large p)
    (ht₁ : 4*p≤3*t) (ht₂ : 3*t≤5*p)
    (hu₁ : 2*t≤u) (hu₂ : 2*u≤5*t) :
    399*p^2 ≤ 1000*(p^2/u)*t ∧ 2*(p^2/u)*t ≤ p^2 := by
  have hp₀ := hp.size
  have hu : 0<u := by omega
  have hs := Nat.mul_div_le (p^2) u
  have ht' := Nat.lt_mul_div_succ (p^2) hu
  have h₁ := Nat.mul_le_mul_right (p^2/u) hu₁
  have h₂ := Nat.mul_le_mul_right (p^2/u+1) hu₂
  have h₃ : 10000*p ≤ p^2 := by rw [sq];exact Nat.mul_le_mul_right p hp₀
  rw [Nat.mul_succ] at ht'
  rw [Nat.mul_succ,Nat.mul_succ,mul_assoc,mul_assoc,mul_comm t _] at h₂
  rw [mul_assoc,mul_comm t _] at h₁
  rw [mul_assoc (1000:ℕ),mul_assoc 2]
  constructor <;> omega

theorem four (hp : Large p) :
    ∃ t u v w : ℕ, t.Prime ∧ u.Prime ∧ v.Prime ∧ w.Prime ∧
      4*p≤3*t ∧ 2*t≤u ∧ 2*t≤v ∧ 2*t≤w ∧
      0<p^2/t ∧ 0<p^2/u ∧ 0<p^2/v ∧ 0<p^2/w ∧
      p^2%u+p^2/u≤p ∧ p^2%v+p^2/v≤p ∧ p^2%w+p^2/w≤p ∧
      p^2%t+p^2/t≤p^2%u+p^2/u ∧ p^2%u<p^2%v+p^2/v ∧
      p^2%v≤p^2%w+p^2/w ∧ p^2%w≤p^2%t := by
  obtain ⟨t,ht,ht₁,ht₂,ht₃,ht₄⟩ := first hp
  have hp₀ := hp.pos
  have hp₁ := hp.size
  let a := (t:ℝ)/p
  have ha : 4/3≤a := (le_div_iff₀ hp₀).mpr (by
    linarith [show (4:ℝ)*p≤3*t by exact_mod_cast ht₁])
  have ha' : a≤5/3 := (div_le_iff₀ hp₀).mpr (by
    linarith [show (3:ℝ)*t≤5*p by exact_mod_cast ht₂])
  obtain ⟨b,hb⟩ := dense hp ha
  have select (k : ℕ) (hk : 34≤k) (hk' : k≤750) :
      ∃ u : ℕ, u.Prime ∧ 2*t≤u ∧
        (2*k-25)*p^2 ≤ 2000*(p^2%u)*t ∧ 1000*(p^2%u)*t ≤ (k+25)*p^2 ∧
        399*p^2≤1000*(p^2/u)*t ∧ 2*(p^2/u)*t≤p^2 := by
    have hk₀ : (34:ℝ)≤k := by exact_mod_cast hk
    have hk₁ : (k:ℝ)≤750 := by exact_mod_cast hk'
    obtain ⟨u,hu,hu₁,hu₂,hu₃,hu₄⟩ := selected hp ha ha' hb
      (x:=k/1000) (by linarith) (by linarith)
    unfold a at hu₁ hu₂ hu₃ hu₄
    field_simp at hu₁ hu₂ hu₃ hu₄
    have hu₁' : 2*t≤u := by exact_mod_cast hu₁
    have hu₂' : 2*u≤5*t := by exact_mod_cast (by linarith : (2:ℝ)*u≤5*t)
    refine ⟨u,hu,hu₁',?_,?_,range_cover hp ht₁ ht₂ hu₁' hu₂'⟩
    · apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 25≤2*k)]
      push_cast
      linarith
    · exact_mod_cast (by linarith : (1000:ℝ)*(p^2%u:ℕ)*t ≤ (k+25)*p^2)
  obtain ⟨u,hu,hu₁,hu₂,hu₃,hu₄,hu₅⟩ := select 720 (by decide) (by decide)
  obtain ⟨v,hv,hv₁,hv₂,hv₃,hv₄,hv₅⟩ := select 370 (by decide) (by decide)
  obtain ⟨w,hw,hw₁,hw₂,hw₃,hw₄,hw₅⟩ := select 34 (by decide) (by decide)
  have hm : 0<p^2 := pow_pos (by omega) _
  have ht₅ := Nat.mul_div_le (p^2) t
  rw [mul_comm t] at ht₅
  have ht₆ : 4*p^2≤3*p*t := by
    rw [sq]
    nlinarith [Nat.mul_le_mul_left p ht₁]
  have hn : 0<p^2/t := Nat.div_pos (by rw [sq];nlinarith) ht.pos
  refine ⟨t,u,v,w,ht,hu,hv,hw,ht₁,hu₁,hv₁,hw₁,hn,
    Nat.pos_of_mul_pos_right (show 0<p^2/u*t by nlinarith),
    Nat.pos_of_mul_pos_right (show 0<p^2/v*t by nlinarith),
    Nat.pos_of_mul_pos_right (show 0<p^2/w*t by nlinarith),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first | apply Nat.lt_of_mul_lt_mul_right (a:=t) | apply Nat.le_of_mul_le_mul_right _ ht.pos
  all_goals try simp only [add_mul]
  all_goals norm_num at *
  all_goals linarith

end A211384Tight
