import A211384Track21CrossPrime

/-!
# The three final doubling quotients at a crossing after a prime
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19

theorem cross_quantize {W F J L : ℕ}
    (hw : C+2≤W) (hf : W≤F+2) (hj : C≤J) (hl : L<C) (hc : J*F≤L*W) :
    W=F+2 ∧ W≤2*C ∧ L+1=C ∧ J=C := by
  have h₁ := (Nat.mul_le_mul_right F hj).trans hc
  have h₂ := (Nat.mul_le_mul_right W (show L+1≤C by omega))
  rw [add_mul,one_mul] at h₂
  have h₃ := Nat.mul_le_mul_left C hf
  rw [mul_add,mul_comm C 2] at h₃
  have h₄ : W=F+2 := by
    by_contra! h
    have h₄ := Nat.mul_le_mul_left C (show W≤F+1 by omega)
    rw [mul_add,mul_one] at h₄
    omega
  have h₅ : L+1=C := by
    by_contra! h
    have h₅ := Nat.mul_le_mul_right W (show L+2≤C by omega)
    rw [add_mul] at h₅
    omega
  refine ⟨h₄,by omega,h₅,?_⟩
  by_contra! hh
  have h₆ := Nat.mul_le_mul_right F (show C+1≤J by omega)
  rw [add_mul,one_mul] at h₆
  omega

theorem CrossLast.prime_twin (hc : CrossLast 2 q z 1 (2*r)) (hr : r.Prime)
    (hl : 4*z<r) (hp : (2*r-1).Prime) :
    mult 2 r=mult 2 (r-1)+2 ∧ mult 2 r≤2*mult 2 z ∧
      mult 2 (2*r)+1=mult 2 z ∧ mult 2 (2*(r-1))=mult 2 z ∧
      mult 2 (2*r-1)=mult 2 z := by
  have hz := hc.source.hz
  obtain ⟨hw,_,_⟩ := hc.prime_bounds hr hl
  have h₀ := OMA.A211384.prime_increment _ (by omega : 3≤2*r-1) hp
  rw [show 2*r-1-1=2*(r-1) by omega,mult_eq 2 (r-1)] at h₀
  have h₁ := OMA.A211384.prime_increment _ (by omega : 3≤r) hr
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (pos _ Nat.prime_two.pos) (pos _ hr.pos))
      ((semi_upper Nat.prime_two hr).trans (Nat.lcm_dvd_mul ..))
  rw [show a 2=3 by decide] at h₂
  have h₃ := greedy (2*r) hc.size
  rw [mult_eq 2 r] at h₃
  have hs : mult 2 r≤ mult 2 (r-1)+2 := by
    have h₂' := mult_lower (show 0<z by omega) 2
    by_contra! hh
    have h₄ := Nat.mul_le_mul_right (a r) (show mult 2 (r-1)+3≤ mult 2 r by omega)
    rw [add_mul,h₁,mul_add,mul_one] at h₄
    have h₅ := mult_lower (show 0<r-1 by omega) 2
    rw [h₁] at h₂ h₃
    omega
  obtain ⟨ha,hb,hc',hd⟩ := cross_quantize hw hs (hc.bound (2*(r-1)) (by omega) (by omega))
    hc.low (hc.prime_pay hr hl)
  refine ⟨ha,hb,hc',hd,?_⟩
  have h₅ := increasing (show 2*(2*r-1)<2*(2*r) by omega)
  rw [mult_eq 2 (2*r-1),h₀,mult_eq 2 (2*r),mult_eq 2 r,h₁,
      mul_add,mul_add,mul_one,mul_one,mul_add,←mul_assoc,←mul_assoc] at h₅
  have h₆ := hc.prime_price hr
  have h₇ := hc.low
  have h₉ := Nat.mul_le_mul_right (a (2*z)) (hc.bound (2*z) (by omega) (by omega))
  rw [←mult_eq,mult_eq 2 z,←mul_assoc] at h₉
  have hi := (Nat.mul_le_mul_left _ (show 3≤a z by
    exact (show 3=a 2 by decide).le.trans (increasing.monotone hz))).trans
    (h₉.trans (increasing.monotone (show 2*(2*z)≤r-1 by omega)))
  have hj := Nat.mul_le_mul h₇.le h₆.le
  rw [mul_left_comm,mul_comm 3] at hj
  have hk : mult 2 (2*r-1)*mult 2 (r-1)≤ mult 2 (2*r)*mult 2 r := by
    by_contra! hh
    have h₄ := Nat.mul_le_mul_right (a (r-1)) hh
    rw [Nat.succ_mul] at h₄
    omega
  exact (cross_quantize hw hs hc.before hc.low hk).2.2.2

end A211384Track20
#print axioms A211384Track20.cross_quantize
#print axioms A211384Track20.CrossLast.prime_twin
