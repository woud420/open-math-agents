import A211384SuperTripleGridChoice

/-!
# Collisions at the singleton terms or earlier inequalities at powers of 3 and 5
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k : ℕ}


/-- The cost bound requires only two earlier smooth triples and nine local tests. -/
theorem estimate (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hq₀ : 4≤q) (hr₀ : 4≤r)
    (ha : a (2*(p*q*r)) ≤ G*M (p*q*r)) (hb : 0<B) (hg : 0<G)
    (hv : factors v) (hn : factors n) (hz : factors z)
    (hu : Far p (225*v)) (hw : Far r n) (hx : Far q z)
    (hf : ¬Failure (2*(p*q*r)) p B) :
    Q 3 (75*v) ≤ B^36*(4*B^2*G*cost p q r)^9 := by
  have h₀ := hu.top hw hx hp.pos hq.pos hr.pos
  have h₀' : 3*(3*(225*v))*n<2*(p*q*r) := by
    have h := (Nat.le_mul_of_pos_right _ hz.pos).trans_lt h₀
    rwa [show 3*(225*v)*(3*n) = 3*(3*(225*v))*n by ring] at h
  have ht : 2025*v<2*(p*q*r) := by
    have h := (Nat.le_mul_of_pos_right _ hn.pos).trans_lt h₀'
    rwa [show 3*(3*(225*v)) = 2025*v by ring] at h
  have hm := mulFactors (show factors 225 from ⟨2,2,by decide⟩) hv
  have hv' := hv.pos
  have hn' : 1<n := by have := hw.1;omega
  have hz' : 1<z := by have := hx.1;omega
  have h₂ := mulFactors Narrow.three hm
  have h₃ := mulFactors Narrow.three hn
  have h₄ : 1<3*(225*v) := by omega
  have h₅ : 1<3*n := by omega
  have h₆ : Balanced (3*(225*v)) (3*n) z B := Classical.byContradiction fun hh =>
    hf (.inl ⟨_,_,_,h₂,h₃,hz,h₄,h₅,hz',h₀,hh⟩)
  have h₇ : Balanced 3 (3*(225*v)) n B := Classical.byContradiction fun hh =>
    hf (.inl ⟨_,_,_,Narrow.three,h₂,hn,by decide,h₄,hn',h₀',hh⟩)
  have h₈ := charge hp hq hr ha hu hw hx h₆ h₇
  rw [show 3*(225*v) = 675*v by ring,show 3*(675*v) = 2025*v by ring] at h₈
  have h₉ := tests hf hv (by have := hu.1;omega) ht
  have hc := cost_pos p q r
  exact h₉.bound hv' hb (by positivity) (by have := hu.2;omega) h₈

/-- A large common factor of the singleton terms, or one of the earlier tests fails. -/
theorem alternative (C : ℕ) (hb : 0<B) (hg : 0<G) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → p≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → C<cost p q r ∨ Failure (2*(p*q*r)) p B := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp choose_far
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (above_two (B^36*(4*B^2*G*C)^9) 3 1 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop 4,
    eventually_ge_atTop (388*k)] with p hp' hp₀ hp₁ q r hpq hpr hp hq hr ha
  obtain ⟨v,hv,hu⟩ := (ht p hp').1
  obtain ⟨n,hn,hw⟩ := (ht r (hp'.trans hpr)).2
  obtain ⟨z,hz,hx⟩ := (ht q (hp'.trans hpq)).2
  refine or_iff_not_imp_right.mpr fun hf => ?_
  have h := estimate hp hq hr (hp₀.trans hpq) (hp₀.trans hpr) ha hb hg hv hn hz hu hw hx hf
  apply lt_of_not_ge
  intro hc
  have h' := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc) _))
  have h'' := Nat.mul_le_mul_right (a (75*v)) h'
  rw [mul_Q] at h''
  exact (hk (75*v) (by have := hu.1;omega) (3*(75*v)) (by omega)).not_ge h''

theorem collision (C : ℕ) (hb : 0<B) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → p≤r → p.Prime → q.Prime → r.Prime →
      Q 2 (p*q*r)=2 → 2<Q 2 (p*q*r-1) →
      C<overlap p q r ∨ Failure (2*(p*q*r)) p B := by
  filter_upwards [alternative C hb (by decide : 0<4)] with p h q r hpq hpr hp hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have ha := two_m (by omega) hv hw
  exact (h q r hpq hpr hp hq hr ha).imp_left (fun he => he.trans_le (cost_le hp hq hr))

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.estimate
#print axioms SuperGrowth.Triple.Uniform.Grid.alternative
#print axioms SuperGrowth.Triple.Uniform.Grid.collision
