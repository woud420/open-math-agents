import A211384TightBand

/-!
# A crossing covered by three overlapping intervals

Use q=p²/t as unit length. The first crossing ends at offset r between
0.06q and 0.10q from p². The three covering crossings have lengths at
least 0.399q and can be prescribed within 0.025q of the desired offsets
on the full band (2t,5t/2].
-/

noncomputable section
namespace A211384Tight
open A211384Box
set_option maxHeartbeats 2000000

variable {p t : ℕ}

theorem first (hp : Large p) :
    ∃ t : ℕ, t.Prime ∧ 4*p ≤ 3*t ∧ 3*t ≤ 5*p ∧
      6*p^2 ≤ 100*(p^2%t)*t ∧ 100*(p^2%t)*t ≤ 10*p^2 := by
  obtain ⟨t,hpr,h₀,h₁,he⟩ := hit (x:=53/1000) hp (by norm_num : (4:ℝ)/3≤4/3)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  have hp₀ := hp.pos
  have h₂ : (47:ℝ)/1000*p ≤ (p^2%t:ℕ) := by linarith
  have h₃ : (↑(p^2%t:ℕ):ℝ) ≤ 59/1000*p := by linarith
  refine ⟨t,hpr,?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith : (4:ℝ)*p ≤ 3*t)
  · exact_mod_cast (by linarith : (3:ℝ)*t ≤ 5*p)
  · exact_mod_cast (by linarith only [mul_le_mul h₂ h₀.le (by positivity) (by positivity), sq_nonneg (p:ℝ)] : (6:ℝ)*p^2 ≤ 100*(p^2%t:ℕ)*t)
  · exact_mod_cast (by linarith only [mul_le_mul h₃ h₁ (by positivity) (by positivity), sq_nonneg (p:ℝ)] : (100:ℝ)*(p^2%t:ℕ)*t ≤ 10*p^2)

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
  have ht₀ : (0:ℝ)<t := by exact_mod_cast ht.pos
  have he : a*p=t := div_mul_cancel₀ _ hp₀.ne'
  have select (k : ℕ) (hk : 34≤k) (hk' : k≤750) :
      ∃ u : ℕ, u.Prime ∧ 2*t≤u ∧
        (k-25)*p^2 ≤ 1000*(p^2%u)*t ∧ 1000*(p^2%u)*t ≤ (k+25)*p^2 ∧
        399*p^2≤1000*(p^2/u)*t ∧ 2*(p^2/u)*t≤p^2 := by
    have hk₀ : (34:ℝ)≤k := by exact_mod_cast hk
    have hk₁ : (k:ℝ)≤750 := by exact_mod_cast hk'
    have hx : 1/65 ≤ (k:ℝ)/(1000*a) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    obtain ⟨u,hu,hu₁,hu₂,hu₃⟩ := hit hp (by linarith : 4/3≤2*a)
      (by linarith) hx (by rw [div_le_iff₀ (by linarith)];linarith)
    have hu₁' : 2*t≤u := by exact_mod_cast (by linarith : (2:ℝ)*t≤u)
    have hu₂' : 2*u≤5*t := by exact_mod_cast (by linarith : (2:ℝ)*u≤5*t)
    have huv : (u:ℝ)/280 * t ≤ 25/1000*(p:ℝ)^2 := by
      have hh : (u:ℝ) ≤ 25/6*p := by linarith [mul_le_mul_of_nonneg_right ha' hp₀.le]
      linarith only [mul_le_mul hh (show (t:ℝ)≤5/3*p by
        linarith [mul_le_mul_of_nonneg_right ha' hp₀.le]) ht₀.le (by positivity),
        sq_nonneg (p:ℝ)]
    have hi : k/(1000*a)*p*(t:ℝ)=k/1000*(p:ℝ)^2 := by
      unfold a
      field_simp
    obtain ⟨hl,hr⟩ := abs_lt.mp hu₃
    refine ⟨u,hu,hu₁',?_,?_,range_cover hp ht₁ ht₂ hu₁' hu₂'⟩
    · apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 25≤k)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hl.le ht₀.le,huv,hi]
    · exact_mod_cast (by linarith only [mul_le_mul_of_nonneg_right hr.le ht₀.le,huv,hi] :
        (1000:ℝ)*(p^2%u:ℕ)*t ≤ (k+25)*p^2)
  obtain ⟨u,hu,hu₁,hu₂,hu₃,hu₄,hu₅⟩ := select 727 (by decide) (by decide)
  obtain ⟨v,hv,hv₁,hv₂,hv₃,hv₄,hv₅⟩ := select 381 (by decide) (by decide)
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
