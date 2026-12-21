import A211384Track22FiniteGreedyOriginOrbitJunction

/-!
# Fresh collisions force a common power at all mixed faces from their first meeting
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginOrbitMixed (p r x u v t w y : Nat) :=
  1<y ∧ y∣x ∧ ¬p∣x/y ∧ ¬r∣x/y ∧ Nat.lcm u v=p*r*y ∧ u∣r*y ∧ v∣p*y ∧
    ∀ k,y∣k → k∣x → t^w∣G p r k

theorem origin_orbit_mixed (hp : IsPrime p) (hr : IsPrime r) (hn : ¬p∣r)
    (hx : 0<x) (hx' : p∣x) (ht : IsPrime t) (hw : 0<w)
    (hu : OriginOrbitHot (r*x) t w ((a x).factorization t) u)
    (hv : OriginOrbitHot (p*x) t w ((a x).factorization t) v) :
    ∃ y,OriginOrbitMixed p r x u v t w y := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hu' : ¬u∣x := fun hd=>Nat.not_lt_of_ge
    (joint_value_dvd (positive hu.1) (positive hx) (divides hd) t)
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right hw) hu.2.2.1)
  have hv' : ¬v∣x := fun hd=>Nat.not_lt_of_ge
    (joint_value_dvd (positive hv.1) (positive hx) (divides hd) t)
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right hw) hv.2.2.1)
  obtain ⟨y,hy,he,hh,hg,h₁,h₂⟩ := origin_orbit_lcm hp hr hn hu.2.1 hu' hv.2.1 hv'
  have hy' : 1<y := by
    have h₀ := Nat.pos_of_dvd_of_pos hy hx
    by_contra! h
    rw [show y=1 by omega,Nat.div_one] at h₁
    exact h₁ hx'
  refine ⟨y,hy',hy,h₁,h₂,he,hh,hg,?_⟩
  intro k hk hd
  have hk' := Nat.pos_of_dvd_of_pos hd hx
  have ha := joint_value_dvd (positive hk') (positive hx) (divides hd) t
  have aux {q d : Nat} (hq : 0<q) (hd' : 0<d) (hd'' : d∣q*y)
      (h : (a x).factorization t+w ≤ (a d).factorization t) :
      t^w∣Q q k := by
    have hq' := q_pos hq hk'
    have hc := joint_value_dvd (positive hd') (positive (Nat.mul_pos hq hk'))
      (divides (Nat.dvd_trans hd'' (Nat.mul_dvd_mul_left _ hk))) t
    rw [←quot,origin_value_mul hq' (positive hk')] at hc
    apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization hq'.ne').mpr
    omega
  exact Nat.dvd_gcd (aux hp' hv.1 hg hv.2.2.1) (aux hr' hu.1 hh hu.2.2.1)

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_mixed
