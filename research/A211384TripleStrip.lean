import A211384TripleCancel

/-!
# Recovering all three pairs with independent exponents
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple

variable {p q r i j k : ℕ}

def lost (p q j : ℕ) := (expense p q).gcd (missing (mult 2 (p*q)) 4 ^ j)

def kept (p q j : ℕ) := ((a p).lcm (a q))*missing (expense p q) (missing (mult 2 (p*q)) 4 ^ j)

theorem kept_eq (hp : 0<p) (hq : 0<q) (j : ℕ) :
    kept p q j*lost p q j = a (p*q) := by
  unfold kept lost missing
  rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left ..),expense_eq hp hq]

theorem kept_pos (hp : 0<p) (hq : 0<q) (j : ℕ) : 0<kept p q j :=
  Nat.pos_of_mul_pos_right (by rw [kept_eq hp hq];exact pos _ (Nat.mul_pos hp hq) :
    0 < kept p q j * lost p q j)

theorem kept_div (hp : 0<p) (hq : 0<q) (j : ℕ) :
    a (p*q) ∣ kept p q j*missing (mult 2 (p*q)) 4 ^ j := by
  conv_lhs => rw [←kept_eq hp hq j]
  exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right ..)

theorem joint_recovery (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ht : LocalTest (p*q*r) 2 4) (i j k : ℕ) :
    M (p*q*r) = ((kept p r j).lcm (kept q r k)).lcm (kept p q i) := by
  have hn := eight hp hq hr
  apply Nat.dvd_antisymm
  · have hb := Nat.lcm_pos (Nat.lcm_pos (kept_pos hp.pos hr.pos j)
      (kept_pos hq.pos hr.pos k)) (kept_pos hp.pos hq.pos i)
    apply stripped (by omega) (by decide : 0<2) (by decide : 0<2*2) hb ht
    intro t hh
    rw [mul_assoc p q r,factors hp hq hr] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h|h|h <;> subst t
    · rw [mul_assoc p q r,Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨k,(kept_div hq.pos hr.pos k).trans (Nat.mul_dvd_mul_right
        ((Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..)) _)⟩
    · rw [mul_right_comm,Nat.mul_div_cancel _ hq.pos]
      exact ⟨j,(kept_div hp.pos hr.pos j).trans (Nat.mul_dvd_mul_right
        ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..)) _)⟩
    rw [Nat.mul_div_cancel _ hr.pos]
    exact ⟨i,(kept_div hp.pos hq.pos i).trans (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right ..) _)⟩
  rw [A211384OddTriple.triple_lcm hp hq hr,←kept_eq hp.pos hr.pos j,
    ←kept_eq hq.pos hr.pos k,←kept_eq hp.pos hq.pos i]
  exact Nat.lcm_dvd (Nat.lcm_dvd
    ((dvd_mul_right ..).trans ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..)))
    ((dvd_mul_right ..).trans ((Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..))))
    ((dvd_mul_right ..).trans (Nat.dvd_lcm_right ..))

end Triple

end A211384Short
#print axioms A211384Short.Triple.kept_eq
#print axioms A211384Short.Triple.joint_recovery
