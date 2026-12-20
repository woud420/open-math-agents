import A211384Track22FiniteJointLossStripConsequence
import A211384Track22FiniteSquareDilationRate

/-!
# An explicit growing lower bound on the seven prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointStripLog (x : Nat) := (jointRest x).log2
def jointStripBits (x : Nat) := (jointStripLog x).log2+1
def jointStripGoal (x : Nat) := jointStripLog x/(10560*jointStripBits x)

theorem joint_rest_growth (hx : 100≤x) :
    8≤jointRest x ∧ 15*x≤2^8*(jointRest x)^2 := by
  have hl : 8≤jointRest x := le_min (Nat.le_sqrt.mpr (by omega)) (by omega)
  refine ⟨hl,?_⟩
  unfold jointRest
  rcases le_total (Nat.sqrt (5*x)) (x/9) with h|h
  · rw [min_eq_left h]
    have hu := Nat.lt_succ_sqrt (5*x)
    have hv := Nat.le_sqrt.mpr (by omega : 8*8≤5*x)
    nlinarith
  rw [min_eq_right h]
  have hh : 15*x≤256*(x/9) := by omega
  exact le_trans hh (Nat.mul_le_mul_left 256 (Nat.le_self_pow (by decide) _))

theorem joint_rest_length (hx : 100≤x) (hh : 12≤jointStripBits x) :
    jointLength (15*x)≤3*jointStripLog x := by
  have hl : 10≤jointStripLog x := by
    by_contra! h
    have he := Nat.log2_self_le (n:=jointStripLog x)
    unfold jointStripBits at hh
    by_cases hs : jointStripLog x=0
    · rw [hs,show Nat.log2 0=0 by decide] at hh
      omega
    have ht := le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 4≤(jointStripLog x).log2)) (he hs)
    omega
  have hu := (joint_rest_growth hx).2
  have hv : jointRest x<2^(jointStripLog x+1) := Nat.lt_log2_self
  have ht := le_trans hu (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv.le _))
  rw [←Nat.pow_mul,←Nat.pow_add] at ht
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le (by omega : 15*x≠0)) ht)
  exact le_trans (joint_length_log (by omega)) (by omega)

theorem Prior.joint_rest_admissible (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (hh : 12≤jointStripBits x) :
    2^(10*jointStripGoal x*jointLength (15*x))≤a (jointRest x) := by
  have hl : jointStripLog x=Nat.log 2 (jointRest x) := Nat.log2_eq_log_two
  have hu : jointStripBits x=Nat.log 2 (jointStripLog x)+1 := by
    rw [jointStripBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by unfold jointRest;omega : jointRest x<n) hl hu hh
  apply (Nat.pow_le_pow_iff_left (show 352*jointStripBits x≠0 by omega)).mp
  rw [←Nat.pow_mul]
  apply le_trans _ ho
  apply Nat.pow_le_pow_right (by decide)
  have hm := Nat.div_mul_le_self (jointStripLog x) (10560*jointStripBits x)
  apply le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (joint_rest_length hx hh)))
  rw [show 10*jointStripGoal x*(3*jointStripLog x)*(352*jointStripBits x)=
    jointStripGoal x*(10560*jointStripBits x)*jointStripLog x by ring,Nat.pow_two]
  exact Nat.mul_le_mul_right _ hm

end A211384Rounding
#print axioms A211384Rounding.joint_rest_growth
#print axioms A211384Rounding.joint_rest_length
#print axioms A211384Rounding.Prior.joint_rest_admissible
