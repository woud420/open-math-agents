import A211384GrowthTripleDichotomy
import A211384GrowthTripleHighMiddle

/-!
# A comparison containing the common divisor of all three singleton terms
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

def Covered (x y z B : ℕ) : Prop :=
  Triple.overlap x y z * pairs x y z ≤ B*(a (x*y*z)*singles x y z)

def Upper (u v w H : ℕ) : Prop :=
  a (2*(u*v*w))*singles u v w ≤ H*Triple.overlap u v w*pairs u v w

theorem Upper.swap (h : Upper u v w H) : Upper u w v H := by
  unfold Upper pairs singles Triple.overlap at *
  rwa [mul_right_comm u w v,mul_right_comm (a u) (a w),
    Nat.gcd_assoc,Nat.gcd_comm (a w),←Nat.gcd_assoc,mul_comm w v,
    mul_comm (a (u*w)) (a (u*v))]

theorem Upper.flip (h : Upper u v w H) : Upper v u w H := by
  unfold Upper pairs singles Triple.overlap at *
  rw [mul_comm v u,mul_comm (a v) (a u),Nat.gcd_comm (a v),
    mul_right_comm (a (u*v)) (a (v*w))]
  exact h

theorem top (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hd : mult 2 (u*v*w)=2) (he : ¬Decrease (2*(u*v*w))) : Upper u v w 2 := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hu hv hw)) hd
  exact pair_upper hu hv hw hd (H:=1) (by rw [one_mul,(reset he (by omega) hd).1])

/-- The third factor can be kept unchanged. -/
theorem change (hu : 0<u) (hv : 0<v) (hw : 0<w) (hx : 0<x) (hy : 0<y)
    (hb : 0<B) (hl : x*y<2*(u*v)) (h : Upper u v w H)
    (hs : Triple.overlap u v w ∣ Triple.overlap x y w)
    (hc : Covered x y w B) :
    a (x*y)*mult w x*mult w y < B*H*(a (u*v)*mult w u*mult w v) := by
  let g := Triple.overlap u v w
  have hg : 0<g := overlap_pos hu _ _
  have hd := Nat.le_of_dvd (overlap_pos hx y w) hs
  have h₁ := ((Nat.mul_le_mul_right _ hd).trans hc).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
      (increasing (show x*y*w<2*(u*v*w) by rw [←mul_assoc 2];exact Nat.mul_lt_mul_of_pos_right hl hw))
      (singles_pos hx hy hw)) hb)
  have h₂ := (Nat.mul_lt_mul_of_pos_right h₁ (singles_pos hu hv hw)).trans_le
    (show B*(a (2*(u*v*w))*singles x y w)*singles u v w ≤
        B*(H*g*pairs u v w)*singles x y w by
      rw [←mul_assoc B,mul_right_comm (B*_ : ℕ) (singles x y w), mul_assoc B]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  apply Nat.lt_of_mul_lt_mul_right (a:=g*a x*a y*a u*a v*a w)
  unfold pairs singles at h₂
  rw [mul_comm x w,mul_comm y w,mul_comm u w,mul_comm v w,
    mult_eq w x,mult_eq w y,mult_eq w u,mult_eq w v] at h₂
  unfold g at *
  convert h₂ using 1 <;> first | rfl | ring


def PairChecks (u v w B : ℕ) : Prop := Covered v v w B ∧ Covered u (2*u) w B

theorem common_repeated (u v w : ℕ) :
    Triple.overlap u v w ∣ Triple.overlap v v w := by
  unfold Triple.overlap
  rw [Nat.gcd_self]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)) (Nat.gcd_dvd_right ..)

theorem common_double (u v w : ℕ) :
    Triple.overlap u v w ∣ Triple.overlap u (2*u) w := by
  have h : Triple.overlap u v w ∣ a u := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  exact Nat.dvd_gcd (Nat.dvd_gcd h (h.trans (term_dvd (dvd_mul_left ..)))) (Nat.gcd_dvd_right ..)

theorem pair_change (hu : u.Prime) (hv : v.Prime) (hw : w.Prime) (ho : u<v)
    (ht : v<2*u) (h : Upper u v w H) (hc : PairChecks u v w B) (hb : 0<B)
    (hr : mult w u ≤ mult w (2*u)) :
    a (v*v)*a (2*(u*u)) < (B*H)^2*(a (u*v)*a (u*v)) := by
  have h₁ := change hu.pos hv.pos hw.pos hv.pos hv.pos hb
    (by rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right ht hv.pos)
    h (common_repeated ..) hc.1
  have h₂ := change hu.pos hv.pos hw.pos hu.pos (Nat.mul_pos (by decide : 0<2) hu.pos) hb
    (by rw [mul_left_comm];exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left ho hu.pos) (by decide))
    h (common_double ..) hc.2
  rw [mul_left_comm u 2] at h₂
  have h₃ := (Nat.mul_le_mul_left _ hr).trans_lt h₂
  have h₄ := Nat.mul_lt_mul_of_lt_of_lt h₁ h₃
  apply Nat.lt_of_mul_lt_mul_right (a:=(mult w u*mult w v)^2)
  convert h₄ using 1 <;> ring

end A211384Short.Mid
#print axioms A211384Short.Mid.pair_change
#print axioms A211384Short.Mid.top
#print axioms A211384Short.Mid.change
