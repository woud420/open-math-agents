import A211384SuperTripleGridTelescope

/-!
# Uniform bounds from a finite-dimensional collection of inequalities
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


/-- Only four unordered triples, with the bases belonging to {3^i 5^j}. -/
def Profile (N D : ℕ) : Prop :=
  ∀ u v w d, Scale u → Scale v → Scale w → factors d → D≤d → u*v*w*d<N →
    Third u v w d 1

theorem f_nonneg (hd : 0<d) : 0≤f d :=
  Real.log_nonneg (by exact_mod_cast (apos hd : 1≤a d))

theorem Profile.local_E (h : Profile N D) (hD : 0<D) (hu : Scale u) (hv : Scale v)
    (hw : Scale k) (hd : factors d) (ht : u*v*k*d<N) :
    E u v k d ≤ 4*f (25*D) * ((D-d : ℕ) : ℝ) := by
  have hu' := hu.factors.pos
  have hv' := hv.factors.pos
  have hw' := hw.factors.pos
  have hd' := hd.pos
  by_cases he : D≤d
  · have h' := (h _ _ _ _ hu hv hw hd he ht).log hu' hv' hw' hd' (by decide)
    rw [show L 1=0 by simp [L],zero_add] at h'
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero]
    exact sub_nonpos.mpr h'
  have h₀ : 1≤((D-d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1≤D-d)
  have h₁ : ∀ x y, Scale x → Scale y → f (x*y*d) ≤ f (25*D) := by
    intro x y hx hy
    exact f_mono (Nat.mul_pos (Nat.mul_pos hx.factors.pos hy.factors.pos) hd')
      (Nat.mul_le_mul (Nat.mul_le_mul hx.bounds.2 hy.bounds.2) (by omega))
  have h₂ := f_mono hd' (by omega : d≤25*D)
  have h₃ := f_nonneg (by positivity : 0<25*D)
  have h₄ := mul_le_mul_of_nonneg_left h₀ h₃
  unfold E
  linarith only [h₁ u v hu hv,h₁ u k hu hw,h₁ v k hv hw,h₂,h₄,
    f_nonneg (by positivity : 0<u*v*k*d),f_nonneg (by positivity : 0<u*d),
    f_nonneg (by positivity : 0<v*d),f_nonneg (by positivity : 0<k*d)]

theorem Profile.global_E (h : Profile N D) (hD : 0<D)
    (hx : factors x) (hy : factors y) (hz : factors z) (hd : factors d) (ht : x*y*z*d<N) :
    E x y z d ≤ 4*f (25*D) * D^4 := by
  have h₀ : 0≤4*f (25*D) := mul_nonneg (by norm_num) (f_nonneg (by positivity))
  have h₁ := telescope (D:=D) h₀ hx hy hz hd ht
    (fun _ _ _ _ hu hv hw hd ht => h.local_E hD hu hv hw hd ht)
  have h₂ : ((D-d : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D d
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤4*f (25*D)*D*D*D)).trans_eq
    (by ring))

theorem L_le (hx : 0<x) (hy : 0<y) (h : L x ≤ L y) : x≤y := by
  exact_mod_cast (Real.log_le_log_iff
    (by exact_mod_cast hx : (0:ℝ)<x) (by exact_mod_cast hy : (0:ℝ)<y)).mp h

theorem Profile.balanced (h : Profile N D) (hD : 0<D)
    (hx : factors x) (hy : factors y) (hz : factors z) (ht : x*y*z<N)
    (hb : 0<B) (he : 4*f (25*D) * D^4 ≤ L B) : Balanced x y z B := by
  have h₁ := h.global_E hD hx hy hz (show factors 1 from ⟨0,0,by decide⟩)
    (by rwa [mul_one])
  have hf : f 1=0 := by rw [f,show a 1=1 by decide];simp [L]
  simp only [E,mul_one,hf] at h₁
  apply L_le (pairs_pos hx.pos hy.pos hz.pos)
    (Nat.mul_pos hb (Nat.mul_pos (apos (Nat.mul_pos (Nat.mul_pos hx.pos hy.pos) hz.pos))
      (singles_pos hx.pos hy.pos hz.pos)))
  have h₂ := apos (Nat.mul_pos hx.pos hy.pos)
  have h₃ := apos (Nat.mul_pos hx.pos hz.pos)
  have h₄ := apos (Nat.mul_pos hy.pos hz.pos)
  have h₅ := apos (Nat.mul_pos (Nat.mul_pos hx.pos hy.pos) hz.pos)
  have h₆ := apos hx.pos
  have h₇ := apos hy.pos
  have h₈ := apos hz.pos
  unfold pairs singles
  rw [L_mul (Nat.mul_pos h₂ h₃) h₄,L_mul h₂ h₃,
    L_mul hb (Nat.mul_pos h₅ (Nat.mul_pos (Nat.mul_pos h₆ h₇) h₈)),
    L_mul h₅ (Nat.mul_pos (Nat.mul_pos h₆ h₇) h₈),L_mul (Nat.mul_pos h₆ h₇) h₈,L_mul h₆ h₇]
  unfold f at h₁ he
  linarith only [h₁,he]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Profile.balanced
