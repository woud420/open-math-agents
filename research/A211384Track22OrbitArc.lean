import A211384Track22OrbitSeamTest

/-!
# A flat half interval forces a doubling nonincrease at the lower scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_prime (hp : IsPrime p) (hj : 1<j) (he : p=2*j+1)
    (hk : Q 2 p ≤ Q 2 j) :
    Q 2 (2*j) ≤ Q 2 p := by
  have ha := prime_step hp (by omega)
  rw [show p-1=2*j by omega] at ha
  have hv := Nat.le_mul_of_pos_right (Q 2 j) (positive (by omega : 0<j))
  rw [quot] at hv
  have hg := gap (by omega : 2*(2*j)≤2*p)
  apply Nat.le_of_not_lt
  intro hh
  have := Nat.mul_le_mul_right (a (2*j)) hh
  rw [Nat.succ_mul,quot] at this
  rw [←quot 2 p,ha,Nat.mul_succ] at hg
  omega

theorem Prior.orbit_arc_even (h : Prior n) (hj : 1<j) (he : p=2*j+1)
    (hn : 2*(p*j+j)<n) (hv : 2∣j) (hk : Q 2 (p*j+j) ≤ Q 2 j) :
    Q 2 (2*j) ≤ Q 2 j := by
  have hh : p*j+j=(j+1)*(2*j) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,show p+1=2*(j+1) by omega,
      Nat.mul_assoc,Nat.mul_left_comm]
  rw [hh] at hn hk
  exact Nat.le_trans (h.row (by decide) (by omega) (by omega) (.inr (by omega)) hn) hk

theorem Prior.orbit_arc_binary (h : Prior n) (hj : 1<j) (hp : IsPrime p)
    (he : p=2*j+1) (hn : 2*(p*j+j)<n)
    (hb : Q 2 (p*j) ≤ Q 2 j) (hk : Q 2 (p*j+j) ≤ Q 2 j) :
    Q 2 (2*j) ≤ Q 2 j := by
  by_cases hv : 2∣j
  · exact h.orbit_arc_even hj he hn hv hk
  have hl := h.row (by decide : 0<2) (by omega : 0<j) hp.large (.inr hv)
    (by rw [Nat.mul_comm j p];omega)
  rw [Nat.mul_comm j p] at hl
  have hm := Nat.le_trans hl hb
  exact Nat.le_trans (orbit_arc_prime hp hj he hm) hm

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_prime
#print axioms A211384Rounding.Prior.orbit_arc_even
#print axioms A211384Rounding.Prior.orbit_arc_binary
