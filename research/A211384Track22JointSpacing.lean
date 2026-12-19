import A211384Track22JointSemi

/-!
# Every pair of close odd divisors bounds a binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def JointSparse (z : Nat) :=
  ∀ r s, r∣z → s∣z → ¬2∣r → ¬2∣s → r<s → 2*r<s

theorem Peak.joint_low (h : Peak 2 q z) (hr : 1<r) (ho : ¬2∣r) (hd : z=r*x) :
    2*(q*x)<2*q*z ∧ Q 2 (q*x)≤Q 2 z := by
  have hz := h.base
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hq := h.pair.right.large
  exact ⟨by rw [←Nat.mul_assoc]
            exact Nat.mul_lt_mul_of_pos_left (lt_index hr hx) (by omega),
    h.joint_project hr (.inr ho) hx⟩

theorem TripleGrowth.joint_sparse (hg : TripleGrowth) (b : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q → JointSparse z := by
  obtain ⟨t,ht⟩ := hg.isolated b
  refine ⟨t+4,?_⟩
  rintro q z h hb hq r s ⟨x,hx⟩ ⟨y,hy⟩ hr hs hl
  have hz := h.base
  have hp := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hu := Nat.pos_of_mul_pos_left (by omega : 0<s*y)
  apply Nat.lt_of_not_ge
  intro he
  have hi : y<x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hl hu) (hy.symm.trans hx)
  have hv : x≤2*y := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    rw [Nat.mul_left_comm r 2 y,←Nat.mul_assoc 2 r,←hx,hy]
    exact Nat.mul_le_mul_right _ he
  have h₁ := Nat.le_mul_of_pos_right q hu
  have h₂ := Nat.mul_le_mul_left q (show y+1≤x by omega)
  rw [Nat.mul_succ] at h₂
  have h₃ := Nat.mul_le_mul_left q hv
  rw [Nat.mul_left_comm q 2 y] at h₃
  obtain ⟨hm,ha⟩ := h.joint_low (by omega) hr hx
  obtain ⟨_,hc⟩ := h.joint_low (by omega) hs hy
  exact ht _ _ _ h.before (by omega) (by omega) h₃ hm (Nat.le_trans hc hb) (Nat.le_trans ha hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_low
#print axioms A211384Rounding.TripleGrowth.joint_sparse
