import A211384Track22RecoverStepSelect

/-!
# From a selected set of prime products to a family of fits
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {P U V : Finset ℕ} {S : Finset (Finset ℕ)}
variable {Y F G M A B D J N H R : ℕ}

theorem StepSelection.family (h : StepSelection P U S H F (D*J) s)
    (hp : StepPool P Y b) (ha : Anchor A B F G Y M)
    (hn : 0 < N) (ht : 12*(B*stepProd H P) ∣ N) (hj : 0 < J) (hd : 2 ≤ D)
    (hr : D*J ≤ 2^H) :
    StepFamily S (fun _ => A*stepProd H U) (fun V => B*stepProd H V) N J D := by
  have hl : 1 < #S := by
    rw [h.card]
    exact hd.trans (Nat.le_mul_of_pos_right _ hj)
  have hs (V) (hv : V ∈ S) (W) (hw : W ∈ S) (he : V ≠ W) :
      Spaced (A*stepProd H U) (B*stepProd H W) (12*(B*stepProd H V)) (D*J) := by
    obtain ⟨p,hp',hu,hv'⟩ := h.fresh hv hw he
    exact hp.space h.top (h.lower V hv).1 ha.smooth.1 ha.smooth.2
      ((h.lower W hw).1 hp') hu hv' hr
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p^H) hp') _)
  refine ⟨hn,hj,h.card.ge,hd,?_,?_,hs⟩
  · intro V hv
    exact dvd_trans (Nat.mul_dvd_mul_left 12 (Nat.mul_dvd_mul_left B
      (prod_dvd_prod_of_subset V P (fun p => p^H) (h.lower V hv).1))) ht
  intro V hv
  obtain ⟨W,hw,he⟩ := exists_mem_ne hl V
  exact (hs W hw V hv he).one

theorem Anchor.scales (h : Anchor A B F G Y M) (hf : 2 ≤ F)
    (hu : y ≤ x) (hv : F*x ≤ F*y+y) :
    12*G*(B*y)+12*(B*y) ≤ 12*G*(A*x) ∧ F*(A*x) ≤ F*(B*y)+4*(B*y) := by
  have ha := Nat.mul_le_mul h.lower hu
  have hb : 2*x ≤ 3*y := by
    have := Nat.mul_le_mul_right (x-y) hf
    rw [Nat.mul_sub,Nat.mul_sub] at this
    omega
  have hc := Nat.mul_le_mul_left B hv
  have ht := Nat.mul_le_mul_left B hb
  have hd := Nat.mul_le_mul_right x h.upper
  constructor <;> linarith

theorem step_outer (hf : 0 < F) (hd : 4*N ≤ F*d) (hh : F*x ≤ F*y+4*y) :
    x*N ≤ y*(N+d) := by
  have h₁ := Nat.mul_le_mul_right N hh
  have h₂ := Nat.mul_le_mul_left y hd
  apply Nat.le_of_mul_le_mul_left _ hf
  linarith

theorem StepSelection.scale (h : StepSelection P U S H F R s)
    (hp : StepPool P Y b) (ha : Anchor A B F G Y M) (hb : Y ≤ b)
    (hf : 2 ≤ F) (hd : 4*N ≤ F*d) (hw : M*b^(H*s)*N ≤ w) (hv : V ∈ S) :
    StepScale (A*stepProd H U) (B*stepProd H V) (12*G) d b w N ∧
      A*stepProd H U+B*stepProd H V ≤ 2*(M*b^(H*s)) := by
  obtain ⟨hu',hv'⟩ := h.close V hv
  obtain ⟨hu,hv''⟩ := ha.scales hf hu' hv'
  obtain ⟨hs,ht⟩ := h.lower V hv
  obtain ⟨hy,hl⟩ := hp.bound hs H
  have hx := (hp.bound h.top H).2
  rw [h.length] at hx
  rw [ht] at hl
  have hm := Nat.mul_le_mul ha.bound.1 hx
  have he := Nat.mul_le_mul ha.bound.2 hl
  have hh : stepSmooth b A := fun p hp' h' => (ha.smooth.1 p hp' h').trans hb
  have hh' : stepSmooth b B := fun p hp' h' => (ha.smooth.2 p hp' h').trans hb
  exact ⟨⟨Nat.mul_pos ha.den hy,hu,step_outer (by omega) hd hv'',
    (Nat.mul_le_mul_right _ hm).trans hw,hh.mul (hp.smooth h.top H),
    hh'.mul (hp.smooth hs H)⟩,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepSelection.family
#print axioms A211384Rounding.LastFall.Anchor.scales
#print axioms A211384Rounding.LastFall.step_outer
#print axioms A211384Rounding.LastFall.StepSelection.scale
