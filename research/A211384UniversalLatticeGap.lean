import A211384UniversalProper
import A211384DilationRectangle

/-!
# Quantitative exclusions at both predecessors

Let D and E be the increments at x and y and P=DE. At each predecessor
there have to be two gcds strictly larger than P. A prime power in that
term can contribute only a common divisor of the two adjacent terms in
at least one of the two gcds. Its complementary factor c therefore
satisfies c*gcd(a x,a(x-1)) > P times the minimum of the two lcm excesses.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y z t n r j P q c A B X : ℕ}

theorem common_step (x : ℕ) : common x∣incrementAt x :=
  Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem prime_cofactor_split (hq : q.Prime) (hx : X=q^j*c) :
    X.gcd A ∣ c*A.gcd B ∨ X.gcd B ∣ c*A.gcd B := by
  have hs (T : ℕ) : X.gcd T ∣ c*(q^j).gcd T := by
    rw [←Nat.gcd_mul_left,hx,mul_comm (q^j)]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((Nat.gcd_dvd_right ..).trans (dvd_mul_left ..))
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left (q^j) A)
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left (q^j) B)
  rcases le_total u v with h|h
  · have h₀ : (q^j).gcd A ∣ (q^j).gcd B := by rw [hu,hv];exact pow_dvd_pow _ h
    exact .inl ((hs A).trans (Nat.mul_dvd_mul_left _ (Nat.dvd_gcd
      (Nat.gcd_dvd_right ..) (h₀.trans (Nat.gcd_dvd_right ..)))))
  have h₀ : (q^j).gcd B ∣ (q^j).gcd A := by rw [hu,hv];exact pow_dvd_pow _ h
  exact .inr ((hs B).trans (Nat.mul_dvd_mul_left _ (Nat.dvd_gcd
    (h₀.trans (Nat.gcd_dvd_right ..)) (Nat.gcd_dvd_right ..))))

theorem pair_cofactor (hx : 2≤x) (hz : 0<z)
    (h₀ : Below z x P) (h₁ : Below z (x-1) P) (hq : q.Prime) (ha : a z=q^j*c) :
    P * min (excess z x) (excess z (x-1)) < c * common x := by
  have hc : 0<c := Nat.pos_of_mul_pos_left (ha ▸ pos _ hz : 0<q^j*c)
  have hg : 0<common x := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  rcases prime_cofactor_split (A:=a x) (B:=a (x-1)) hq ha with h|h
  · exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans_lt
      (h₀.excess_bound.trans_le (Nat.le_of_dvd (Nat.mul_pos hc hg) h))
  exact (Nat.mul_le_mul_left _ (min_le_right ..)).trans_lt
    (h₁.excess_bound.trans_le (Nat.le_of_dvd (Nat.mul_pos hc hg) h))

theorem LightPair.rectangle_below (h : LightPair x y) (ho : y≤x) (hg : 1 < incrementAt y) :
    let P := incrementAt x*incrementAt y
    Below (x-1) y P ∧ Below x (y-1) P ∧ Below (x-1) (y-1) P := by
  intro P
  have hx := h.left
  have hy := h.right
  have h₀ : 0<x := by omega
  have h₁ : 0<y := by omega
  have h₂ := incrementAt_pos h₀
  have h₃ : incrementAt x<P := by
    simpa [P] using Nat.mul_lt_mul_of_pos_left hg h₂
  refine ⟨⟨by omega,h₁,(rectangle_move hx h₁ h.small h₃.le).2 h₃⟩,
    ⟨h₀,by omega,?_⟩,h.lower hg⟩
  have h₇ := fast_prior (show 0<x-1 by omega) (by omega) (show y-1<y by omega)
    hy ho le_rfl h.jump h.small
  rw [mul_comm x,mult_eq (y-1) x,←mul_assoc,mul_comm P,mul_comm (a x)]
  exact Nat.mul_lt_mul_of_pos_right h₇ (pos _ h₀)

theorem LightPair.predecessor_cofactors (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) (hq : q.Prime) :
    let D := incrementAt x
    let E := incrementAt y
    let P := D*E
    (a (y-1)=q^j*c →
      P * min (excess (y-1) x) (excess (y-1) (x-1)) < c*common x ∧ E<c) ∧
    (a (x-1)=q^j*c →
      P * min (excess (x-1) y) (excess (x-1) (y-1)) < c*common y ∧ D<c) := by
  intro D E P
  have hx := h.left
  have hy := h.right
  obtain ⟨h₀,h₁,h₂⟩ := h.rectangle_below ho hg
  have aux {i z : ℕ} (hi : 2 ≤ i) (hz : 0<z) (hb : Below z i P)
      (hb' : Below z (i-1) P) (ha : a z=q^j*c) :
      P * min (excess z i) (excess z (i-1)) < c*common i ∧ P<c*incrementAt i := by
    have h₃ := pair_cofactor hi hz hb hb' hq ha
    have h₄ := lt_min (excess_pos hz (show 0 < i by omega))
      (excess_pos hz (show 0 < i-1 by omega))
    have h₅ := Nat.le_of_dvd (incrementAt_pos (show 0 < i by omega)) (common_step i)
    exact ⟨h₃,(Nat.le_mul_of_pos_right _ h₄).trans_lt (h₃.trans_le
      (Nat.mul_le_mul_left _ h₅))⟩
  constructor
  · intro ha
    obtain ⟨hl,hs⟩ := aux hx (by omega) h₁.symm h₂.symm ha
    exact ⟨hl,Nat.lt_of_mul_lt_mul_right (a:=D) (by rw [mul_comm E];exact hs)⟩
  intro ha
  obtain ⟨hl,hs⟩ := aux hy (by omega) h₀ h₂ ha
  exact ⟨hl,Nat.lt_of_mul_lt_mul_right hs⟩

theorem LightPair.predecessor_excess (h : LightPair x y)
    (hg : 1 < incrementAt y) (hr : r*10^j ≤ (x-1).gcd (y-1))
    (hl : 200 ≤ (x-1).lcm (y-1)) :
    incrementAt x*incrementAt y*(r*81^j)<(a (x-1)).gcd (a (y-1)) := by
  have hu := h.lower hg
  exact (Nat.mul_le_mul_left _ (excess_decade hu.left hu.right hl hr)).trans_lt hu.excess_bound

/-- A sufficient descent test at two predecessor terms. -/
def LatticeTest (x y : ℕ) : Prop :=
  let P := incrementAt x*incrementAt y
  (a (x-1)).gcd (a (y-1)) ≤ P*((x-1).gcd (y-1)) ∨
  (∃ r j, r*10^j ≤ (x-1).gcd (y-1) ∧ 200 ≤ (x-1).lcm (y-1) ∧
    (a (x-1)).gcd (a (y-1)) ≤ P*(r*81^j)) ∨
  (∃ q j c : ℕ, q.Prime ∧ a (y-1)=q^j*c ∧ c*common x≤P) ∨
  (∃ q j c : ℕ, q.Prime ∧ a (x-1)=q^j*c ∧ c*common y≤P)

theorem LightPair.no_lattice (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) : ¬LatticeTest x y := by
  let P := incrementAt x*incrementAt y
  have hl := h.lower hg
  have hx := h.left
  have hy := h.right
  have aux {z i c : ℕ} (hz : 0<z) (hi : 2 ≤ i) (h' :
      P * min (excess z i) (excess z (i-1)) < c*common i) : P<c*common i :=
    (Nat.le_mul_of_pos_right _ (lt_min (excess_pos hz (show 0 < i by omega))
      (excess_pos hz (show 0 < i-1 by omega)))).trans_lt h'
  intro ht
  rcases ht with hh|⟨r,j,hr,he,hh⟩|⟨q,j,b,hq,ha,hh⟩|⟨q,j,b,hq,ha,hh⟩
  · exact hh.not_gt ((Nat.mul_le_mul_left _ (excess_gcd hl.left hl.right)).trans_lt
      hl.excess_bound)
  · exact hh.not_gt (h.predecessor_excess hg hr he)
  · exact hh.not_gt (aux (c:=b) (by omega) hx ((h.predecessor_cofactors ho hg hq).1 ha).1)
  exact hh.not_gt (aux (c:=b) (by omega) hy ((h.predecessor_cofactors ho hg hq).2 ha).1)

theorem lattice_descent (hy : 26≤y) (hc : ¬y.Prime) (ho : y≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (ht : LatticeTest x y) : Bad y ∧ Earlier n := by
  have h₀ := incrementAt_pos (show 0<x by omega)
  have h₁ : incrementAt y≤1 := by
    by_contra! hh
    have h₂ : LightPair x y :=
      ⟨by omega,by omega,hh.trans_le (Nat.le_mul_of_pos_left _ h₀),
        (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    exact h₂.no_lattice ho hh ht
  have h₂ := increasing (show y-1<y by omega)
  have h₃ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₄
  exact ⟨h₃,y,h₄.trans_le hxy,h₃⟩

end A211384Global
#print axioms A211384Global.prime_cofactor_split
#print axioms A211384Global.LightPair.predecessor_cofactors
#print axioms A211384Global.LightPair.predecessor_excess
#print axioms A211384Global.LightPair.no_lattice
#print axioms A211384Global.lattice_descent
