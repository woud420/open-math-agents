import A211384UniversalLatticeGap

/-!
# A square estimate with all common index factors retained

For a light pair x ≥ y let P=J(x)*J(y), with J(y)>1.
Write F(t,z)=max(gcd(t,z), r*81^j) for any r*10^j ≤ gcd(t,z)
if lcm(t,z) ≥ 200, and take F=gcd at smaller indices.
For t=y-1 the two independent lower bounds on the term gcds together give
(P*F(t,x)+1)(P*F(t,x-1)+1) ≤ a(t)*gcd(a(x),a(x-1)).
At t=y the same holds without the first +1.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y n z r j P : ℕ}

def floorIndex (x y : ℕ) : ℕ :=
  let g := x.gcd y
  let j := Nat.log 10 g
  if 200≤x.lcm y then max g ((g/10^j)*81^j) else g

theorem floorIndex_le (hx : 0<x) (hy : 0<y) :
    floorIndex x y ≤ excess x y := by
  unfold floorIndex
  dsimp only
  split
  · exact max_le (excess_gcd hx hy) (excess_decade hx hy (by assumption)
      (Nat.div_mul_le_self ..))
  exact excess_gcd hx hy

theorem floorIndex_gcd (x y : ℕ) : x.gcd y ≤ floorIndex x y := by
  unfold floorIndex
  dsimp only
  split
  · exact le_max_left ..
  exact le_rfl

theorem gcd_pair_dvd (A B T : ℕ) : T.gcd A * T.gcd B ∣ T * A.gcd B := by
  rw [←Nat.gcd_mul_lcm,mul_comm T (A.gcd B)]
  exact Nat.mul_dvd_mul
    (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))
      ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)))
    (Nat.lcm_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))

theorem pair_row_square (hx : 2≤x) (hz : 0<z)
    (h₁ : Below z x P) (h₂ : Below z (x-1) P) :
    (P*floorIndex z x+1)*(P*floorIndex z (x-1)+1) ≤ a z * common x := by
  have h₀ : 0<common x := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  have h₃ := (Nat.mul_le_mul_left _ (floorIndex_le h₁.left h₁.right)).trans_lt h₁.excess_bound
  have h₄ := (Nat.mul_le_mul_left _ (floorIndex_le h₂.left h₂.right)).trans_lt h₂.excess_bound
  exact (Nat.mul_le_mul h₃ h₄).trans (Nat.le_of_dvd (Nat.mul_pos (pos _ hz) h₀)
    (gcd_pair_dvd ..))

theorem LightPair.both_squares (h : LightPair x y) (ho : y≤x) (hg : 1 < incrementAt y) :
    let P := incrementAt x*incrementAt y
    (P*floorIndex (y-1) x+1)*(P*floorIndex (y-1) (x-1)+1) ≤ a (y-1) * common x ∧
    (P*floorIndex (x-1) y+1)*(P*floorIndex (x-1) (y-1)+1) ≤ a (x-1) * common y ∧
    P*floorIndex y x*(P*floorIndex y (x-1)+1) ≤ a y * common x ∧
    P*floorIndex x y*(P*floorIndex x (y-1)+1) ≤ a x * common y := by
  intro P
  obtain ⟨h₁,h₂,h₃⟩ := h.rectangle_below ho hg
  have hx := h.left
  have hy := h.right
  refine ⟨pair_row_square hx (by omega) h₂.symm h₃.symm,
    pair_row_square hy (by omega) h₁ h₃,?_,?_⟩
  · have h₀ : 0<common x := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
    have h₄ := h.symm.excess_bound
    rw [mul_comm (incrementAt y)] at h₄
    have h₅ := (Nat.mul_le_mul_left _ (floorIndex_le (by omega : 0<y)
      (by omega : 0<x))).trans h₄
    have h₆ := (Nat.mul_le_mul_left _ (floorIndex_le h₁.symm.left h₁.symm.right)).trans_lt
      h₁.symm.excess_bound
    exact (Nat.mul_le_mul h₅ h₆).trans (Nat.le_of_dvd (Nat.mul_pos (pos _ (by omega)) h₀)
      (gcd_pair_dvd ..))
  have h₀ : 0<common y := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  have h₅ := (Nat.mul_le_mul_left _ (floorIndex_le (by omega : 0<x)
    (by omega : 0<y))).trans h.excess_bound
  have h₆ := (Nat.mul_le_mul_left _ (floorIndex_le h₂.left h₂.right)).trans_lt h₂.excess_bound
  exact (Nat.mul_le_mul h₅ h₆).trans (Nat.le_of_dvd (Nat.mul_pos (pos _ (by omega)) h₀)
    (gcd_pair_dvd ..))

theorem LightPair.odd_bound (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) (he : 2∣x-1) (hf : 2∣y-1) :
    let P := incrementAt x*incrementAt y
    (P+1)*(2*P+1) ≤ a (y-1)*common x := by
  intro P
  have hy := h.right
  have hy₀ : 0<y-1 := by omega
  have h₀ := (Nat.gcd_pos_of_pos_left x hy₀).trans_le (floorIndex_gcd (y-1) x)
  have h₁ := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hy₀)
    (Nat.dvd_gcd hf he)).trans (floorIndex_gcd (y-1) (x-1))
  exact (Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h₀) 1)
    (Nat.add_le_add_right (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ h₁) 1)).trans
    (h.both_squares ho hg).1

end A211384Global
#print axioms A211384Global.floorIndex_le
#print axioms A211384Global.gcd_pair_dvd
#print axioms A211384Global.LightPair.both_squares
#print axioms A211384Global.LightPair.odd_bound
