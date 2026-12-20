import A211384Track22FiniteJointLossTagDescent
import A211384Track22FiniteSpanDoubleSix

/-!
# Ternary charges at odd binary peaks supported on six primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointTern (x r : Nat) := r∈(3*x).primeFactors.erase 3 ∧ 5≤r

def jointTern (x r : Nat) := 2*(x/r)
def jointTernQ (x r : Nat) := Q 3 (jointTern x r)

theorem JointTern.prime (h : JointTern x r) : Nat.Prime r :=
  (Nat.mem_primeFactors.mp (Finset.mem_erase.mp h.1).2).1

theorem JointTern.dvd (h : JointTern x r) : r∣x :=
  (h.prime.dvd_mul.mp (Nat.mem_primeFactors.mp (Finset.mem_erase.mp h.1).2).2.1).resolve_left
    (by intro hd; have := h.2;have := Nat.le_of_dvd (by decide : 0<3) hd;omega)

theorem JointTern.pos (h : JointTern x r) : 1<jointTern x r := by
  have hx := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp h.1).2).2.2
  have := Nat.div_pos (Nat.le_of_dvd (by omega) h.dvd) h.prime.pos
  unfold jointTern
  omega

theorem JointTern.eq (h : JointTern x r) : r*jointTern x r=2*x := by
  rw [jointTern,Nat.mul_left_comm,Nat.mul_div_cancel' h.dvd]

theorem JointTern.low (h : JointTern x r) (hs : JointTern x s) (hh : s≠r) :
    10≤jointTern x r := by
  have h₁ : s∣r*(x/r) := by rw [Nat.mul_div_cancel' h.dvd];exact hs.dvd
  have h₂ := (hs.prime.dvd_mul.mp h₁).resolve_left (by
    intro hd
    exact hh ((prime_iff.mpr h.prime).factors s hd |>.resolve_left
      (Nat.ne_of_gt hs.prime.one_lt)))
  have h₃ := h.pos
  unfold jointTern at *
  have := Nat.le_of_dvd (by omega) h₂
  have := hs.2
  omega

theorem joint_tern_q_pos (h : JointTern x r) : 0<jointTernQ x r :=
  q_pos (by decide) (Nat.zero_lt_of_lt h.pos)

theorem joint_tern_any (ho : ¬2∣3*x) (hr : r∈(3*x).primeFactors.erase 3) : JointTern x r := by
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hr
  obtain ⟨hi,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have h₂ := hi.two_le
  have h₃ : 2≠r := by intro h;rw [h] at ho;exact ho hd
  have h₄ := odd_prime_not_even (prime_iff.mpr hi) (by omega)
  exact ⟨hr,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.JointTern.eq
#print axioms A211384Rounding.JointTern.low
#print axioms A211384Rounding.joint_tern_any
