import A211384Track22OriginCornerJoint
import A211384Track22FiniteCornerFour

/-!
# A square dividing the lcm computed strictly before the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_finset_square {α : Type} (s : Finset α) (f : α → Nat) :
    s.lcm f ^ 2 = s.lcm (fun i=>f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.lcm_insert,Finset.lcm_insert,←ih]
    exact Nat.pow_lcm_pow.symm

def jointBudget (p q z : Nat) :=
  (cornerPairs z).lcm (fun v=>cornerJoint p q v.1 v.2)

def squareBudget (p q z : Nat) :=
  (cornerPairs z).lcm (fun v=>cornerSquare p q v.1 v.2)

theorem corner_joint_budget (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z ∣ jointBudget p q z := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_mono_fun
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  exact corner_raw_joint (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large)
    hi.1 hj.1 hi.2.2 hj.2.2 hi.2.1 hj.2.1

theorem corner_square_budget (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    jointBudget p q z ^ 2 ∣ squareBudget p q z := by
  rw [jointBudget,corner_finset_square]
  apply Finset.lcm_mono_fun
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  exact corner_joint_square hp hq hi.1 hj.1

end A211384Rounding
#print axioms A211384Rounding.corner_finset_square
#print axioms A211384Rounding.corner_joint_budget
#print axioms A211384Rounding.corner_square_budget
