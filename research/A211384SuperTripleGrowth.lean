import A211384SuperTripleFive

/-!
# A fixed weight is absorbed by growth above the doubling scale
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

def price (p q G B : ℕ) := G*a (p*q)*B^(8*p*q+4)

theorem charge (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hb : 0<B) (hv : a (2*(p*q*r)) ≤ G*M (p*q*r))
    (ht : 0<t) (ht' : r≤4*t) :
    Bound t B (2*(p*q*r)) p q r 1 (price p q G B) := by
  have h₀ : 2*(p*q*r)/t + r/t ≤ 8*p*q+4 := by
    have h₁ : 2*(p*q*r)/t ≤ 8*p*q := by
      apply (Nat.div_le_iff_le_mul_add_pred ht).mpr
      have := Nat.mul_le_mul_left (2*p*q) ht'
      nlinarith
    have h₂ : r/t≤4 := (Nat.div_le_iff_le_mul_add_pred ht).mpr (by omega)
    omega
  have h₁ := Nat.pow_le_pow_right hb h₀
  unfold Bound W price
  rw [one_mul]
  calc
    _ = a (2*(p*q*r))*a r*B^(2*(p*q*r)/t+r/t) := by rw [pow_add];ring
    _ ≤ G*a (p*q)*(a (p*r)*a (q*r))*B^(8*p*q+4) :=
      Nat.mul_le_mul (cost hp hq hr hv) h₁
    _ = G*a (p*q)*B^(8*p*q+4)*(a (p*r)*a (q*r)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)))

theorem growth (p q C : ℕ) (hb : 0<B) (hp : 0<p) (hq : 0<q) :
    ∀ᶠ r : ℕ in atTop, ∀ t, Growth (2*(p*q*r)) r t B C := by
  let K := 2*p*q
  have hK : 0<K := Nat.mul_pos (Nat.mul_pos (by decide) hp) hq
  obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two (C^2) (2*K+1) K hK (by omega))
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with r hr hr' t i j hi hj hl
  rw [show 2*(p*q*r)=K*r by unfold K; ring] at hl
  have hj' := Nat.lt_of_mul_lt_mul_right hl
  have hl' : (2*K+1)*i ≤ K*j := by
    have := Nat.mul_le_mul_left K (show 2*i+1 ≤ j by omega)
    nlinarith
  apply wgap hb (Nat.mul_le_mul_right r (by omega))
  exact hm (i*r) (hr.trans (Nat.le_mul_of_pos_left _ hi)) (j*r)
    (by rw [←mul_assoc _ i r,←mul_assoc K j r];exact Nat.mul_le_mul_right _ hl')

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.charge
#print axioms SuperGrowth.Triple.growth
