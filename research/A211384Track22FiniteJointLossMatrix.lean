import A211384Track22FiniteJointLossVal

/-!
# Every pair above the diagonal contributes to the common denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f g : Nat → Nat} {l : Nat}

theorem JointFirst.val (h : JointFirst p z (jointFoot p q z) t k i)
    (hp : IsPrime p) (ht : IsPrime t) :
    k≤jointVal p q z t i :=
  ((prime_iff.mp ht).pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) h.1.1))).ne').mp h.2.1

theorem JointFirst.step (h : JointFirst p z (jointFoot p q z) t k i)
    (hp : IsPrime p) (ht : IsPrime t) (hk : 0<k) :
    t∣multiplier (p*i) ∧ ¬p∣z/i := by
  cases k with
  | zero => omega
  | succ k => simpa only [Nat.zero_add,Nat.pow_one] using h.charge (l:=0) h hp ht

def JointGrid (p q z t n : Nat) (f g : Nat → Nat) :=
  IsPrime t ∧ n=(requirement p q z).factorization t ∧ 0<n ∧
    JointWalk p z (jointFoot p q z) t n f ∧
    JointWalk q z (jointFoot q p z) t n g

theorem Peak.joint_grid_walk (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : IsPrime t) (hn : 0<(requirement p q z).factorization t) :
    ∃ f g, JointGrid p q z t ((requirement p q z).factorization t) f g := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hz' := Nat.zero_lt_of_lt h.base
  have hr := requirement_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz'
  have hd := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hr.ne').mpr (Nat.le_refl _)
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨f,hf⟩ := joint_walk_start hp hq hz' ha ht hn hd
  obtain ⟨g,hg⟩ := joint_walk_start hq hp hz' hb ht hn (by rw [need_symm q p];exact hd)
  exact ⟨f,g,ht,rfl,hn,hf,hg⟩

theorem JointGrid.cell (h : JointGrid p q z t n f g)
    (hp : IsPrime p) (hq : IsPrime q) (hk : k≤n) (hl : l≤n) (hn : n<k+l) :
    t^(k+l-n)∣cornerRaw p q z (f k) (g l) ∧
    t∣multiplier (p*f k) ∧ t∣multiplier (q*g l) ∧ ¬p∣z/f k ∧ ¬q∣z/g l := by
  obtain ⟨ht,he,_,hf,hg⟩ := h
  have hi := hf.1 k (by omega) hk
  have hj := hg.1 l (by omega) hl
  obtain ⟨ha,h₁⟩ := hi.step hp ht (by omega)
  obtain ⟨hb,h₂⟩ := hj.step hq ht (by omega)
  refine ⟨?_,ha,hb,h₁,h₂⟩
  have hu := hi.val hp ht
  have hv := hj.val hq ht
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz := Nat.zero_lt_of_lt hi.1.2.1
  have hx := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hi.1 hj.1)
    (requirement_pos hp' hq' hz)
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hx.ne',
    joint_val_grid hp hq hz hi.1 hj.1 (by omega) (by omega)]
  omega

end A211384Rounding
#print axioms A211384Rounding.JointFirst.val
#print axioms A211384Rounding.JointFirst.step
#print axioms A211384Rounding.Peak.joint_grid_walk
#print axioms A211384Rounding.JointGrid.cell
