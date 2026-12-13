import A211384TightBand

/-!
# A crossing covered by three overlapping intervals

Use q=p²/t as unit length. The first crossing ends at offset r between
0.067q and 0.111q from p². The three covering crossings have lengths at
least 0.399q and can be prescribed within 0.032q of the offsets measured from r
on the full band (2t,5t/2].
-/

noncomputable section
namespace A211384Tight
open A211384Box
set_option maxHeartbeats 2000000

variable {p t : ℕ}

theorem first (hp : Large p) :
    ∃ t : ℕ, t.Prime ∧ 32*p ≤ 25*t ∧ 5*t ≤ 8*p ∧
      67*p^2 ≤ 1000*(p^2%t)*t ∧ 1000*(p^2%t)*t ≤ 111*p^2 := by
  obtain ⟨t,hpr,h₀,h₁,he⟩ := hit (x:=61/1000) hp (by norm_num : (32:ℝ)/25≤32/25)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  have hp₀ := hp.pos
  have h₂ : (53:ℝ)/1000*p ≤ (p^2%t:ℕ) := by linarith
  have h₃ : (↑(p^2%t:ℕ):ℝ) ≤ 69/1000*p := by linarith
  refine ⟨t,hpr,?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith : (32:ℝ)*p ≤ 25*t)
  · exact_mod_cast (by linarith : (5:ℝ)*t ≤ 8*p)
  · exact_mod_cast (by linarith only [mul_le_mul h₂ h₀.le (by positivity) (by positivity), sq_nonneg (p:ℝ)] : (67:ℝ)*p^2 ≤ 1000*(p^2%t:ℕ)*t)
  · exact_mod_cast (by linarith only [mul_le_mul h₃ h₁ (by positivity) (by positivity), sq_nonneg (p:ℝ)] : (1000:ℝ)*(p^2%t:ℕ)*t ≤ 111*p^2)

private theorem range_cover {u : ℕ} (hp : Large p)
    (ht₁ : 32*p≤25*t) (ht₂ : 5*t≤8*p)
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
      32*p≤25*t ∧ 2*t≤u ∧ 2*t≤v ∧ 2*t≤w ∧
      0<p^2/t ∧ 0<p^2/u ∧ 0<p^2/v ∧ 0<p^2/w ∧
      p^2%u+p^2/u≤p ∧ p^2%v+p^2/v≤p ∧ p^2%w+p^2/w≤p ∧
      p^2%t+p^2/t≤p^2%u+p^2/u ∧ p^2%u<p^2%v+p^2/v ∧
      p^2%v≤p^2%w+p^2/w ∧ p^2%w≤p^2%t := by
  obtain ⟨t,ht,ht₁,ht₂,ht₃,ht₄⟩ := first hp
  have hp₀ := hp.pos
  have hp₁ := hp.size
  let a := (t:ℝ)/p
  have ha : 32/25≤a := (le_div_iff₀ hp₀).mpr (by
    linarith [show (32:ℝ)*p≤25*t by exact_mod_cast ht₁])
  have ha' : a≤8/5 := (div_le_iff₀ hp₀).mpr (by
    linarith [show (5:ℝ)*t≤8*p by exact_mod_cast ht₂])
  have ht₀ : (0:ℝ)<t := by exact_mod_cast ht.pos
  have he : a*p=t := div_mul_cancel₀ _ hp₀.ne'
  let y : ℝ := ↑(p^2%t:ℕ)*t/(p:ℝ)^2
  have hy₁ : 67/1000 ≤ y := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [show (67:ℝ)*p^2 ≤ 1000*(p^2%t:ℕ)*t by exact_mod_cast ht₃]
  have hy₂ : y ≤ 111/1000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show (1000:ℝ)*(p^2%t:ℕ)*t ≤ 111*p^2 by exact_mod_cast ht₄]
  have select (k : ℝ) (hk : -32≤k) (hk' : k≤636) :
      ∃ u : ℕ, u.Prime ∧ 2*t≤u ∧
        (k-32)*(p:ℝ)^2 + 1000*(p^2%t:ℕ)*t ≤ 1000*(p^2%u:ℕ)*t ∧
        1000*(p^2%u:ℕ)*(t:ℝ) ≤ (k+32)*p^2 + 1000*(p^2%t:ℕ)*t ∧
        399*p^2≤1000*(p^2/u)*t ∧ 2*(p^2/u)*t≤p^2 := by
    have hx : 1/48 ≤ (y+k/1000)/a := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    obtain ⟨u,hu,hu₁,hu₂,hu₃⟩ := hit hp (by linarith : 32/25≤2*a)
      (by linarith) hx (by rw [div_le_iff₀ (by linarith)];linarith)
    have hu₁' : 2*t≤u := by exact_mod_cast (by linarith : (2:ℝ)*t≤u)
    have hu₂' : 2*u≤5*t := by exact_mod_cast (by linarith : (2:ℝ)*u≤5*t)
    have huv : (u:ℝ)/200 * t ≤ 32/1000*(p:ℝ)^2 := by
      have hh : (u:ℝ) ≤ 4*p := by linarith [mul_le_mul_of_nonneg_right ha' hp₀.le]
      linarith only [mul_le_mul hh (show (t:ℝ)≤8/5*p by
        linarith [mul_le_mul_of_nonneg_right ha' hp₀.le]) ht₀.le (by positivity),
        sq_nonneg (p:ℝ)]
    have hi : (y+k/1000)/a*p*(t:ℝ) = (p^2%t:ℕ)*t+k/1000*(p:ℝ)^2 := by
      unfold a y
      field_simp
    obtain ⟨hl,hr⟩ := abs_lt.mp hu₃
    refine ⟨u,hu,hu₁',?_,?_,range_cover hp ht₁ ht₂ hu₁' hu₂'⟩
    · linarith only [mul_le_mul_of_nonneg_right hl.le ht₀.le,huv,hi]
    · linarith only [mul_le_mul_of_nonneg_right hr.le ht₀.le,huv,hi]
  obtain ⟨u,hu,hu₁,hu₂,hu₃,hu₄,hu₅⟩ := select 636 (by norm_num) (by norm_num)
  obtain ⟨v,hv,hv₁,hv₂,hv₃,hv₄,hv₅⟩ := select 302 (by norm_num) (by norm_num)
  obtain ⟨w,hw,hw₁,hw₂,hw₃,hw₄,hw₅⟩ := select (-32) (by norm_num) (by norm_num)
  have hu₂' : 604*p^2+1000*(p^2%t)*t ≤ 1000*(p^2%u)*t :=
    by exact_mod_cast (by linarith only [hu₂] : (604:ℝ)*p^2+1000*(p^2%t:ℕ)*t ≤ 1000*(p^2%u:ℕ)*t)
  have hu₃' : 1000*(p^2%u)*t ≤ 668*p^2+1000*(p^2%t)*t :=
    by exact_mod_cast (by linarith only [hu₃] : (1000:ℝ)*(p^2%u:ℕ)*t ≤ 668*p^2+1000*(p^2%t:ℕ)*t)
  have hv₂' : 270*p^2+1000*(p^2%t)*t ≤ 1000*(p^2%v)*t :=
    by exact_mod_cast (by linarith only [hv₂] : (270:ℝ)*p^2+1000*(p^2%t:ℕ)*t ≤ 1000*(p^2%v:ℕ)*t)
  have hv₃' : 1000*(p^2%v)*t ≤ 334*p^2+1000*(p^2%t)*t :=
    by exact_mod_cast (by linarith only [hv₃] : (1000:ℝ)*(p^2%v:ℕ)*t ≤ 334*p^2+1000*(p^2%t:ℕ)*t)
  have hw₂' : 1000*(p^2%t)*t ≤ 64*p^2+1000*(p^2%w)*t :=
    by exact_mod_cast (by linarith only [hw₂] : (1000:ℝ)*(p^2%t:ℕ)*t ≤ 64*p^2+1000*(p^2%w:ℕ)*t)
  have hw₃' : (p^2%w)*t ≤ (p^2%t)*t :=
    by exact_mod_cast (by linarith only [hw₃] : (↑(p^2%w:ℕ):ℝ)*t ≤ (p^2%t:ℕ)*t)
  have hm : 0<p^2 := pow_pos (by omega) _
  have ht₅ := Nat.mul_div_le (p^2) t
  rw [mul_comm t] at ht₅
  have ht₆ : 32*p^2≤25*p*t := by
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
