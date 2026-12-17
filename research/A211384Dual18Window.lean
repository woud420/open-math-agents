import A211384Dual18Both
import A211384GrowthTripleGeometry

/-!
# How the three doubled singleton terms constrain each shifted triple

The common divisor of the three doubled singleton terms controls the
quotient of the omitted prime. The two other singleton quotients cancel.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

open A211384Short.Triple (singles singles_pos pairs_pos)
variable {z : ℕ}

theorem target (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : Window p q r 2 x y z) (hy : y≤2*r)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r))
    (hb : Balanced x y z) :
    mult 2 (p*r)*defect p q r < 2*mult 2 p*mult 2 r*g3 p q r := by
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.xy)
    (increasing.monotone hw.xz)) (increasing.monotone hw.yz)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.ux)
    (increasing.monotone hy)) (increasing.monotone hw.uz)
  have h₂ := increasing hw.limit
  rw [mult_eq 2,hv,ha] at h₂
  have h₃ := Nat.mul_lt_mul_of_lt_of_le h₂ h₁
    (Nat.mul_pos (Nat.mul_pos (pos _ (Nat.mul_pos (by decide) hp.pos))
      (pos _ (Nat.mul_pos (by decide) hr.pos))) (pos _ hq.pos))
  have h₄ := h₀.trans_lt (hb.trans_lt h₃)
  have h₅ : 0<g3 p q r := A211384Short.Triple.overlap_pos hp.pos q r
  have h₆ := Nat.mul_lt_mul_of_pos_right h₄ h₅
  rw [mul_assoc 2 p r,mult_eq 2 (p*r),mult_eq 2 p,mult_eq 2 r] at h₆
  apply Nat.lt_of_mul_lt_mul_right (a:=M (p*q*r)*singles p q r)
  calc
    _ = mult 2 (p*r)*(termPairs p q r*g3 p q r) := by
      rw [mul_comm _ (M (p*q*r)*_),mul_left_comm,defect_eq hp hq hr]
      rfl
    _ = mult 2 (p*r)*a (p*r)*a (p*q)*a (q*r)*g3 p q r := by
      unfold termPairs A211384Short.Triple.pairs
      ring
    _ < _ := h₆.trans_eq (by unfold singles;ring)

theorem shifted (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : Window p q r 2 x y z) (hy : y≤2*r)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r))
    (hk : k * M (p*q*r) ∣ twicePairs p q r)
    (hb : Balanced x y z) :
    k*mult 2 q < 2*mult 2 (p*q)*mult 2 (q*r)*g3 (2*p) (2*q) (2*r) := by
  have h₀ := target hp hq hr hw hy hv ha hb
  have h₁ := doubled hp hq hr hk
  have hm {s : ℕ} (hs : 0<s) : 0< mult 2 s :=
    (by decide : 0<2).trans_le (mult_lower hs 2)
  have h₂ : 0<gain3 p q r := by
    apply Nat.pos_of_mul_pos_left (a:=g3 p q r)
    rw [gain3_eq]
    exact A211384Short.Triple.overlap_pos (Nat.mul_pos (by decide) hp.pos) _ _
  have h₃ := hm (Nat.mul_pos hp.pos hq.pos)
  have h₄ := hm (Nat.mul_pos hq.pos hr.pos)
  have h₅ := hm (Nat.mul_pos hp.pos hr.pos)
  have h₆ := Nat.le_of_dvd (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h₃ h₅) h₄) h₂) (defect_pos hp hq hr)) h₁
  have h₇ := Nat.mul_lt_mul_of_pos_left h₀ (Nat.mul_pos (Nat.mul_pos h₃ h₄) h₂)
  rw [←gain3_eq]
  apply Nat.lt_of_mul_lt_mul_right (a:=mult 2 p*mult 2 r)
  calc
    _ = k*(mult 2 p*mult 2 q*mult 2 r) := by ring
    _ ≤ _ := h₆
    _ < _ := (show _ = mult 2 (p*q)*mult 2 (q*r)*gain3 p q r*
      (mult 2 (p*r)*defect p q r) by ring).trans_lt (h₇.trans_eq (by ring))

end A211384Dual18
#print axioms A211384Dual18.shifted
