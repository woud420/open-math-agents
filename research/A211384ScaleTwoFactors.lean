import A211384ScaleNoDrop

/-!
# Testing a pair without its product term

For u=md and v=ke, the two cross products dv and eu divide uv.
The terms there are multiples of a(de), with quotients Q_k(de)
and Q_m(de). At a threshold pair their lcm is bounded strictly by
Q_m(d)Q_k(e). Thus a failed test uses terms only at proper divisors
of uv. In particular Q_m(de)Q_k(de) is strictly less than
gcd(Q_m(de),Q_k(de))Q_m(d)Q_k(e).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 700000

variable {x y u v P m k d e n t z b H : ℕ}

theorem multiplier_dvd {i j s : ℕ} (hs : 0<s) (h : i∣j) :
    mult i s∣mult j s := by
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ hs)
  rw [←mult_eq,←mult_eq]
  exact term_dvd (Nat.mul_dvd_mul h dvd_rfl)

theorem Threshold.cross_lcm (h : Threshold x y P)
    (hx : x=m*d) (hy : y=k*e) (hm : 2≤m) (hk : 2≤k) :
    (mult m (d*e)).lcm (mult k (d*e))<mult m d*mult k e := by
  have hd : 0<d := Nat.pos_of_mul_pos_left (hx ▸ h.left)
  have he : 0<e := Nat.pos_of_mul_pos_left (hy ▸ h.right)
  have h₀ := Nat.mul_pos hd he
  have h₁ := Nat.mul_pos (show 0<m by omega) (show 0<k by omega)
  have h₂ := mult_lower h₀ (m*k)
  have h₃ := Nat.lcm_dvd (multiplier_dvd h₀ (dvd_mul_right m k))
    (multiplier_dvd h₀ (dvd_mul_left k m))
  have h₄ : 1<m*k := hm.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact (Nat.le_of_dvd (h₁.trans_le h₂) h₃).trans_lt (h.both_drop hx hy h₄)

theorem Threshold.cross_product (h : Threshold x y P)
    (hx : x=m*d) (hy : y=k*e) (hm : 2≤m) (hk : 2≤k) :
    mult m (d*e)*mult k (d*e)<
      (mult m (d*e)).gcd (mult k (d*e))*(mult m d*mult k e) := by
  have hd : 0<d := Nat.pos_of_mul_pos_left (hx ▸ h.left)
  have he : 0<e := Nat.pos_of_mul_pos_left (hy ▸ h.right)
  have h₀ := Nat.gcd_pos_of_pos_left (mult k (d*e))
    ((show 0<m by omega).trans_le (mult_lower (Nat.mul_pos hd he) m))
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_lt_mul_of_pos_left (h.cross_lcm hx hy hm hk) h₀

def CrossTest (u v : ℕ) : Prop :=
  ∃ m d k e, u=m*d ∧ v=k*e ∧ 2≤m ∧ 2≤k ∧
    mult m d*mult k e≤(mult m (d*e)).lcm (mult k (d*e))

theorem Threshold.no_cross (h : Threshold x y P) : ¬CrossTest x y := by
  rintro ⟨m,d,k,e,hx,hy,hm,hk,h'⟩
  exact (h.cross_lcm hx hy hm hk).not_ge h'

theorem cross_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ∀ u v, 3≤u → u<x → ¬u.Prime → 3≤v → v<y → ¬v.Prime →
      incrementAt x*incrementAt y< incrementAt u → incrementAt x*incrementAt y< incrementAt v →
      CrossTest u v) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨_,u,v,hu,hv,hth,ha,hb⟩
  · exact h
  rcases ha.composite with ⟨hu',hu''⟩
  rcases hb.composite with ⟨hv',hv''⟩
  exact (hth.no_cross (hcheck u v hu' hu hu'' hv' hv hv'' ha.large hb.large)).elim

end A211384Global
#print axioms A211384Global.cross_descent
#print axioms A211384Global.Threshold.cross_product
