import A211384Track22RecoverScalePass

/-!
# A fitted integral step at the end of the dilation
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {J D N : ℕ} {μ : ℝ}

structure ScaleFit (μ : ℝ) (J p t : ℕ) : Prop where
  residue : t%12=9
  left : μ*(p-1:ℝ) + 6/J ≤ t-1
  right : (t:ℝ) + 6/J ≤ μ*p

theorem ScaleFit.inside (h : ScaleFit μ J p t) (hp : 0 < J) (hu : μ ≤ 6)
    (hl : J*l ≤ D) : scaleInside μ D l p (D*(t-1)) (D*t) := by
  have ht : 1 ≤ t := by have := h.residue;omega
  have hh : (l:ℝ) ≤ D/J := (le_div_iff₀' (by positivity)).mpr (by exact_mod_cast hl)
  have he : μ*l ≤ D*(6/(J:ℝ)) := (mul_le_mul hu hh (by positivity)
    (by norm_num)).trans_eq (by ring)
  refine ⟨?_,?_,Nat.mul_le_mul_left _ (Nat.sub_le ..)⟩
  · rw [Nat.cast_mul,Nat.cast_sub ht,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left h.left (Nat.cast_nonneg D),he]
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h.right (Nat.cast_nonneg D),he]

theorem ScaleFit.single (h : ScaleFit μ J p t) (hg : ScaleFit μ J i t)
    (hl : 1 ≤ μ) (hp : 0 < J) : p=i := by
  have hj : 0 < 6/(J:ℝ) := by positivity
  have hh {x y : ℕ} (hx : ScaleFit μ J x t) (hy : ScaleFit μ J y t) : y ≤ x := by
    by_contra! he
    have hs : (x:ℝ)+1 ≤ y := by exact_mod_cast he
    have ht := mul_le_mul_of_nonneg_left (by linarith : (x:ℝ) ≤ y-1)
      (zero_le_one.trans hl)
    linarith [hx.right,hy.left]
  exact le_antisymm (hh hg h) (hh h hg)

theorem ScaleFit.band (h : ScaleFit μ J p t) (hp : 0 < J) (hn : p ≤ N)
    (hu : μ ≤ 1+100/J) (hd : 100*N ≤ J*d) : t ≤ p+d := by
  have ht := h.right
  have hv : 100*(N:ℝ) ≤ J*d := by exact_mod_cast hd
  have he : 100/(J:ℝ)*p ≤ d := by
    rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
    exact le_trans (by gcongr) hv
  have hh := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p)
  have : (t:ℝ) ≤ p+d := by linarith only [ht,he,hh,(by positivity : 0 < 6/(J:ℝ))]
  exact_mod_cast this

theorem ScaleFit.failure (hf : ScaleFit μ J p t) (hp : 3 ≤ p) (hg : p.Prime)
    (ha : a t < 2*a p) (hj : 0 < J) (hu : μ ≤ 6)
    (hl : J*l ≤ D) (hd : 0 < D) (hw : D*t ≤ w) (hs : scaleStable μ D l p) :
    t ∈ changeSet D w := by
  have ht := hf.residue
  have h₁ := Nat.mod_le t 12
  have h₂ := Nat.le_mul_of_pos_left t hd
  refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),hw,?_⟩
  intro he
  have hx := hs _ _ (hf.inside hj hu hl)
  have hh := Nat.le_of_mul_le_mul_left ((scale_move he).mp hx)
    (q_pos hd (by omega : 0 < t-1))
  rw [prime_step (prime_iff.mpr hg) hp,Nat.mul_add,Nat.mul_one] at hh
  have hgap := dilated_step ht
  have hy := Nat.mul_le_mul_right (a (p-1)) hgap
  rw [Nat.add_mul] at hy
  rw [prime_step (prime_iff.mpr hg) hp] at ha
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ScaleFit.inside
#print axioms A211384Rounding.LastFall.ScaleFit.single
#print axioms A211384Rounding.LastFall.ScaleFit.band
#print axioms A211384Rounding.LastFall.ScaleFit.failure
