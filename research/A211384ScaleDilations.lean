import A211384ScaleThreshold

/-!
# Every proper factor forces a strict drop in a dilation quotient

For a minimal pair u,v at threshold P, let u=md, m≥2. Then
  Q_m(dv)<Q_m(d),   Q_m(s)=a(ms)/a(s).
Indeed, P a(dv)≥a(d)a(v) whereas P a(uv)<a(u)a(v).
For u=md and v=ke the joint quotient Q_{mk}(de) is strictly smaller
than Q_m(d) Q_k(e) whenever mk>1.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 1200000

variable {x y u v i j P m k d e : ℕ}

theorem Threshold.base (h : Threshold x y P) (hi : 0 < i) (hj : 0<j)
    (hi' : i≤x) (hj' : j≤y) (hl : i+j<x+y) :
    a i*a j≤P*a (i*j) :=
  le_of_not_gt (fun hs => h.least hi' hj' hl ⟨hi,hj,hs⟩)

theorem Threshold.drop (h : Threshold x y P)
    (hx : x=m*d) (hm : 2≤m) :
    mult m (d*y)<mult m d := by
  have hx₀ := h.left
  have hd : 0<d := Nat.pos_of_mul_pos_left (hx ▸ hx₀)
  have hd' : d<x := by
    rw [hx]
    simpa using Nat.mul_lt_mul_of_pos_right (show 1<m by omega) hd
  have h₀ := h.base hd h.right hd'.le le_rfl (by omega)
  have h₁ := h.small
  rw [hx,mul_assoc m d,mult_eq m (d*y),mult_eq m d,mul_left_comm, mul_assoc] at h₁
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ h₀).trans_lt h₁)

theorem Threshold.both_drop (h : Threshold x y P)
    (hx : x=m*d) (hy : y=k*e) (hm : 1<m*k) :
    mult (m*k) (d*e)<mult m d*mult k e := by
  have hx₀ := h.left
  have hy₀ := h.right
  have hd : 0<d := Nat.pos_of_mul_pos_left (hx ▸ hx₀)
  have he : 0<e := Nat.pos_of_mul_pos_left (hy ▸ hy₀)
  have hd' : d≤x := by rw [hx];exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right (by omega : 0<m*d))
  have he' : e≤y := by rw [hy];exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right (by omega : 0<k*e))
  have hh : x*y=m*k*(d*e) := by rw [hx,hy];ring
  have hl : d*e<x*y := by rw [hh];simpa using Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos hd he)
  have h₀ := h.base hd he hd' he' (by
    by_contra! h'
    rw [show x=d by omega,show y=e by omega] at hl
    omega)
  have h₁ := h.small
  rw [hh,mult_eq (m*k) (d*e),hx,hy,mult_eq m d,mult_eq k e,
    mul_left_comm P,mul_mul_mul_comm (mult m d)] at h₁
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ h₀).trans_lt h₁)

theorem Threshold.retains (h : Threshold x y P)
    (hx : x=m*d) (hm : 2≤m) :
    m+1≤mult m d ∧ (m+1)*a d≤a x := by
  have h₀ := h.drop hx hm
  have hd : 0<d := Nat.pos_of_mul_pos_left (hx ▸ h.left)
  have h₁ : m+1≤mult m d := (mult_lower (Nat.mul_pos hd h.right) m).trans_lt h₀
  refine ⟨h₁,?_⟩
  rw [hx,mult_eq m d]
  exact Nat.mul_le_mul_right _ h₁

theorem Threshold.proper (h : Threshold x y P) (hd' : d<x)
    (hdvd : d∣x) :
    mult (x/d) (d*y)<mult (x/d) d ∧ (x/d+1)*a d≤a x := by
  have hx := (Nat.div_mul_cancel hdvd).symm
  have hm : 2≤x/d := by
    have h₀ := hx
    have h₁ := Nat.lt_of_mul_lt_mul_right
      (show 1*d<x/d*d by rw [one_mul,←h₀];exact hd')
    omega
  exact ⟨h.drop hx hm,(h.retains hx hm).2⟩

theorem LightPair.smaller_drops (h : LightPair x y) :
    let P := incrementAt x*incrementAt y
    ∃ u v, u<x ∧ v<y ∧ Threshold u v P ∧
      P< incrementAt u ∧ P< incrementAt v ∧
      (∀ m d, u=m*d → 2≤m → mult m (d*v)<mult m d) ∧
      (∀ m d, v=m*d → 2≤m → mult m (d*u)<mult m d) ∧
      ∀ m d k e, u=m*d → v=k*e → 1<m*k →
        mult (m*k) (d*e)<mult m d*mult k e := by
  intro P
  obtain ⟨u,v,hu,hv,h₀⟩ := h.threshold
  have h₁ := h.jump.le
  exact ⟨u,v,hu,hv,h₀,(h₀.large h₁).1,(h₀.large h₁).2,
    fun _ _ => h₀.drop,fun _ _ => h₀.symm.drop,fun _ _ _ _ => h₀.both_drop⟩

end A211384Global
#print axioms A211384Global.LightPair.smaller_drops
#print axioms A211384Global.Threshold.proper
