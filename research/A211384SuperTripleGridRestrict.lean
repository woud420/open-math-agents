import A211384SuperTripleGridFour

/-!
# Localizing the full mixed difference at any three small smooth factors
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z : ℕ}

noncomputable def allowance (D : ℕ) := 4*f (25*D) * D^4

theorem Profile.restrict (h : Profile N D) (hD : 0<D)
    (hu : factors u) (hv : factors v) (hw : factors w)
    (hx : factors x) (hy : factors y) (hz : factors z) (ht : (u*x)*(v*y)*(w*z)<N) :
    E (u*x) (v*y) (w*z) 1 ≤ E u v w 1 + 3*allowance D := by
  have h₁ := h.global_E hD hx (mulFactors hv hy) (mulFactors hw hz) hu
    (by rwa [show x*(v*y)*(w*z)*u = u*x*(v*y)*(w*z) by ring])
  have h₂ := h.global_E hD hy (mulFactors hw hz) hu hv (by
    have a₀ := (Nat.le_mul_of_pos_right (u*(v*y)*(w*z)) hx.pos).trans_lt
      (show u*(v*y)*(w*z)*x<N by rwa [show u*(v*y)*(w*z)*x=u*x*(v*y)*(w*z) by ring])
    rwa [show y*(w*z)*u*v = u*(v*y)*(w*z) by ring])
  have h₃ := h.global_E hD hz hu hv hw (by
    have a₀ := (Nat.le_mul_of_pos_right (z*u*v*w) (Nat.mul_pos hx.pos hy.pos)).trans_lt
      (show z*u*v*w*(x*y)<N by rwa [show z*u*v*w*(x*y)=u*x*(v*y)*(w*z) by ring])
    exact a₀)
  rw [split,rotate u (v*y),split,rotate v (w*z),split,rotate w u v]
  simp only [mul_one]
  unfold allowance
  linarith only [h₁,h₂,h₃]

structure Adapt (p q r X Y Z : ℕ) : Prop where
  xp : 0<X
  yp : 0<Y
  zp : 0<Z
  xq : X≤2*p
  yq : Y≤2*q
  zr : Z≤r
  xy : p*q≤X*Y
  xz : p*r≤X*Z
  yz : q*r≤Y*Z
  top : X*Y*Z<2*(p*q*r)

theorem Adapt.pay (h : Adapt p q r X Y Z)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) ≤ G*M (p*q*r)) :
    a (X*Y*Z) * singles X Y Z * a q ≤ G*a (2*p)*a (2*q)*pairs X Y Z := by
  have h₀ := paid hp hq hr ha
  have h₁ : cost p q r ≤ a p :=
    (cost_le hp hq hr).trans (Nat.le_of_dvd (apos hp.pos)
      ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)))
  have h₂ : pairs p q r ≤ pairs X Y Z := Nat.mul_le_mul
    (Nat.mul_le_mul (increasing.monotone h.xy) (increasing.monotone h.xz)) (increasing.monotone h.yz)
  have h₃ := h₀.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂)
  have h₄ : singles X Y Z ≤ a (2*p)*a (2*q)*a r := Nat.mul_le_mul
    (Nat.mul_le_mul (increasing.monotone h.xq) (increasing.monotone h.yq)) (increasing.monotone h.zr)
  have h₅ := Nat.mul_le_mul (increasing.monotone h.top.le) h₄
  apply Nat.le_of_mul_le_mul_right _ (singles_pos hp.pos hq.pos hr.pos)
  calc
    _ ≤ a (2*(p*q*r))*(a (2*p)*a (2*q)*a r)*a q*singles p q r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₅)
    _ = a (2*(p*q*r))*singles p q r*(a (2*p)*a (2*q)*a r*a q) := by ring
    _ ≤ G*a p*pairs X Y Z*(a (2*p)*a (2*q)*a r*a q) := Nat.mul_le_mul_right _ h₃
    _ = _ := by unfold singles;ring

theorem E_lower (hx : factors X) (hy : factors Y) (hz : factors Z)
    (hb : 0<B) (hq : 0<q) (h : a (X*Y*Z)*singles X Y Z*a q ≤ B*pairs X Y Z) :
    f q-L B ≤ E X Y Z 1 := by
  have h₁ := apos (Nat.mul_pos hx.pos hy.pos)
  have h₂ := apos (Nat.mul_pos hx.pos hz.pos)
  have h₃ := apos (Nat.mul_pos hy.pos hz.pos)
  have h₄ := apos (Nat.mul_pos (Nat.mul_pos hx.pos hy.pos) hz.pos)
  have h₅ := apos hx.pos
  have h₆ := apos hy.pos
  have h₇ := apos hz.pos
  have h₈ := L_mono (Nat.mul_pos (Nat.mul_pos h₄ (singles_pos hx.pos hy.pos hz.pos)) (apos hq)) h
  rw [L_mul (Nat.mul_pos h₄ (singles_pos hx.pos hy.pos hz.pos)) (apos hq)] at h₈
  unfold pairs singles at h₈
  rw [L_mul h₄ (Nat.mul_pos (Nat.mul_pos h₅ h₆) h₇),
    L_mul (Nat.mul_pos h₅ h₆) h₇,L_mul h₅ h₆,L_mul hb (Nat.mul_pos (Nat.mul_pos h₁ h₂) h₃),
    L_mul (Nat.mul_pos h₁ h₂) h₃,L_mul h₁ h₂] at h₈
  have hf : f 1=0 := by rw [f,show a 1=1 by decide];simp [L]
  simp only [E,mul_one,hf]
  unfold f
  linarith only [h₈]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Profile.restrict
#print axioms SuperGrowth.Triple.Uniform.Grid.Adapt.pay
#print axioms SuperGrowth.Triple.Uniform.Grid.E_lower
