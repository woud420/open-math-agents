import A211384ScaleTwoFactors

/-!
# A test using only terms at or below half a smaller product

For u=md, m≥2, the lcm of a(u) and a(dv) divides a(uv).
At the minimal pair the stronger bound
  max(m a(dv),lcm(a(u),a(dv))) ≤ (Q_m(d)−1) a(dv)
follows. In particular, if Q_m(d)≤m or if Q_m(d) and Q_v(d)
are coprime, the candidate fails. Both tests use indices at most uv/2.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 800000

variable {x y u v P m k d e n t z b H : ℕ}

def HalfTest (u v : ℕ) : Prop :=
  ∃ m d, u=m*d ∧ 2≤m ∧
    (mult m d≤m ∨ (mult m d).Coprime (mult v d))

theorem Threshold.no_half (h : Threshold x y P) : ¬HalfTest x y := by
  rintro ⟨m,d,hx,hm,h'⟩
  rcases h' with h'|h'
  · have h₀ := (h.retains hx hm).1
    omega
  have h₀ := h.share hx hm
  exact h₀.ne' h'.gcd_eq_one

theorem Threshold.half_bound (h : Threshold x y P) (hp : 1<P)
    (hx : x=m*d) (hm : 2≤m) :
    2*(d*y)≤x*y ∧ 2*x≤x*y ∧
    max (m*a (d*y)) ((a x).lcm (a (d*y))) ≤ (mult m d-1)*a (d*y) := by
  have hd : 0<d := Nat.pos_of_mul_pos_left (hx ▸ h.left)
  have hy := h.symm.toBelow.two hp.le
  have h₀ := h.drop hx hm
  have h₁ : x*y=m*(d*y) := by rw [hx,mul_assoc]
  have h₂ := Nat.mul_le_mul_right (a (d*y))
    (show mult m (d*y)≤mult m d-1 by omega)
  rw [←mult_eq,←h₁] at h₂
  have h₃ := Nat.lcm_dvd (term_dvd (dvd_mul_right x y))
    (term_dvd (show d*y∣x*y by rw [h₁];exact dvd_mul_left ..))
  have h₄ := mult_lower (Nat.mul_pos hd h.right) m
  refine ⟨h₁.symm ▸ Nat.mul_le_mul_right _ hm,?_,max_le ?_ ?_⟩
  · rw [mul_comm 2];exact Nat.mul_le_mul_left _ hy
  · exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.le_of_dvd (pos _ (Nat.mul_pos h.left h.right)) h₃).trans h₂

theorem half_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ∀ u v, 3≤u → u<x → ¬u.Prime → 3≤v → v<y → ¬v.Prime →
      incrementAt x*incrementAt y< incrementAt u → incrementAt x*incrementAt y< incrementAt v →
      HalfTest u v ∨ HalfTest v u ∨ CrossTest u v) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨_,u,v,hu,hv,hth,ha,hb⟩
  · exact h
  rcases ha.composite with ⟨hu',hu''⟩
  rcases hb.composite with ⟨hv',hv''⟩
  rcases hcheck u v hu' hu hu'' hv' hv hv'' ha.large hb.large with h|h|h
  · exact (hth.no_half h).elim
  · exact (hth.symm.no_half h).elim
  exact (hth.no_cross h).elim

end A211384Global
#print axioms A211384Global.half_descent
#print axioms A211384Global.Threshold.half_bound
