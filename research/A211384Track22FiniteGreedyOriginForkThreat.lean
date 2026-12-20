import A211384Track22FiniteGreedyOriginForkCompare

/-!
# A credit supporting two incomparable losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originForkCut (p s : Nat) := originCurrent p (s*(4*originBoxes p s))

def originForkPrice (p z b c s d : Nat) :=
  let k := originForkCut p s
  4*d^originBoxes p s*(originLocalFee p z (Nat.lcmUpto b) k s*c^originLocalCount k s)^originBoxes p s

def OriginForkCollision (p z b s d : Nat) :=
  ∃ j∈originSpread p z (originRadius p s) d (originForkCut p s), OriginSharedForeign (p*p*z) (p*p*j) b

theorem origin_fork_cut_le (p : Nat) (hs : 2≤s) : originRadius p s≤originForkCut p s := by
  unfold originRadius originForkCut originCurrent
  rw [←Nat.pow_mul]
  by_cases hp : p=0
  · subst p;simp
  apply Nat.pow_le_pow_right (by omega)
  have hv : 2≤originBoxes p s := by
    have h₁ := origin_radius_large (Nat.pos_of_ne_zero hp) (by omega : 0<s)
    have h₂ := (Nat.le_log2 (by omega : originRadius p s≠0)).mpr
      (show 2^1≤originRadius p s by omega)
    exact le_trans (show 2≤(originRadius p s).log2+1 by omega) (Nat.le_self_pow (by omega) _)
  have := Nat.mul_le_mul_left s (Nat.mul_le_mul_left 4 hv)
  omega

theorem Peak.origin_fork_threat (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hs' : 2≤s) (hu : originRadius p (s*s)≤z) (hc : 0<c) (hd : 0<d)
    (he : originForkPrice p z b c s d^4≤a (z-1)) :
    OriginForkCollision p z b s d ∨
      OriginInnerTip p z c (originForkCut p s) s d := by
  by_contra! ht
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz' := Nat.zero_lt_of_lt h.base
  let k := originForkCut p s
  have hm : ∀ j∈originSpread p z (originRadius p s) d k,OriginMinor (p*p*z) (p*p*j) (Nat.lcmUpto b) := by
    intro j hj
    obtain ⟨i,hi,hj'⟩ := Finset.mem_biUnion.mp hj
    have hu := (origin_spread_row h.pair.left hz' hd hi hj').1.1
    exact of_not_not fun he'=>ht.1 ⟨j,hj,origin_minor_shared (Nat.mul_pos (Nat.mul_pos hp hp) hu) he'⟩
  obtain ⟨w,hw,hw',hv⟩ := h.origin_tip_max hd ho
  have hl := h.origin_tip_pay hu hd ho (Nat.lcmUpto_pos b) hc hm ht.2 hw hv
  have hb := origin_spread_debits h.pair.left hz' hd (origin_fork_cut_le p hs') ho hl
  have hu := h.before.origin_purse h.pair.left h.base
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hp)) hn ho 1
  rw [Nat.mul_comm 4 (originBoxes p s),Nat.pow_mul] at hw'
  have hy := positive (by omega : 0<z-1)
  have hk := joint_surge_room he hu hw' (by rw [one_pow];exact hy : (1:Nat)^4≤a (z-1))
  rw [Nat.mul_one] at hk
  have hx : 4*(originPurse p z 1 (originRadius p s)*d^originBoxes p s*
      (w*originLocalFee p z (Nat.lcmUpto b) k s*c^originLocalCount k s)^originBoxes p s)≤a (z-1) := by
    apply le_trans _ hk
    change _ ≤ 4*d^originBoxes p s*(originLocalFee p z (Nat.lcmUpto b) k s*c^originLocalCount k s)^originBoxes p s*_
    rw [Nat.mul_assoc w,Nat.mul_pow w]
    apply le_of_eq
    ring
  have h₀ := Nat.mul_le_mul_right (faceCredits p p z z) hx
  rw [Nat.mul_assoc] at h₀
  have hj := Nat.mul_le_mul_right (faceCredits p p z z)
    (show 2≤a (z-1) by have := above (by omega : 1<z-1);omega)
  have hh' := h.face_joint hz hs hf hh
  unfold k originForkCut originBoxes at *
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_fork_threat
