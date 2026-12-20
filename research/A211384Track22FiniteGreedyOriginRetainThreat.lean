import A211384Track22FiniteGreedyOriginRetainCenter

/-!
# Repeated-prime losses with no large incomparable collisions require a reverse imbalance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRepeatedCut (p s : Nat) := originCurrent p (s*(4*s))

def originInnerPrice (p z b c s : Nat) :=
  let k := originRepeatedCut p s
  4*(originLocalFee p z (Nat.lcmUpto b) k s*c^originLocalCount k s)^s

def OriginCollision (p z b s : Nat) :=
  ∃ j∈originSheets p z (originRepeatedCut p s), OriginSharedForeign (p*p*z) (p*p*j) b

theorem origin_cut_le (p : Nat) (hs : 2≤s) : originRadius p s≤originRepeatedCut p s := by
  unfold originRadius originRepeatedCut originCurrent
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have := Nat.mul_le_mul_right (4*s) (by omega : 2≤s)
  omega

theorem Peak.origin_threat (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hs' : 2≤s) (hc : 0<c)
    (he : originInnerPrice p z b c s^4≤a (z-1)) :
    OriginCollision p z b s ∨ OriginInner p z c (originRepeatedCut p s) := by
  by_contra! ht
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz' := Nat.zero_lt_of_lt h.base
  let k := originRepeatedCut p s
  have hm : ∀ j∈originSheets p z k,OriginMinor (p*p*z) (p*p*j) (Nat.lcmUpto b) := by
    intro j hj
    obtain ⟨i,hi,hj'⟩ := Finset.mem_biUnion.mp hj
    have hu := (origin_sheet_row h.pair.left hz' hi hj').1.1
    exact of_not_not fun he'=>ht.1 ⟨j,hj,origin_minor_shared (Nat.mul_pos (Nat.mul_pos hp hp) hu) he'⟩
  obtain ⟨w,hw,hw',hv⟩ := h.origin_local_max ho
  have hl := h.origin_inner_pay hn ho (Nat.lcmUpto_pos b) hc hm ht.2 hw hv
  have hb := origin_outer_ratio h.pair.left hz' (origin_cut_le p hs') hl
  have hu := h.before.origin_purse h.pair.left h.base
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hp)) hn ho 1
  rw [Nat.mul_comm 4 s,Nat.pow_mul] at hw'
  have hy := positive (by omega : 0<z-1)
  have hk := joint_surge_room he hu hw' (by rw [one_pow];exact hy : (1:Nat)^4≤a (z-1))
  rw [Nat.mul_one] at hk
  have hx : 4*(originPurse p z 1 (originRadius p s)*
      (w*originLocalFee p z (Nat.lcmUpto b) k s*c^originLocalCount k s)^s)≤a (z-1) := by
    apply le_trans _ hk
    change _ ≤ 4*(originLocalFee p z (Nat.lcmUpto b) k s*c^originLocalCount k s)^s*_
    rw [Nat.mul_assoc w,Nat.mul_pow w]
    apply le_of_eq
    ring
  have h₀ := Nat.mul_le_mul_right (faceCredits p p z z) hx
  rw [Nat.mul_assoc] at h₀
  have hj := Nat.mul_le_mul_right (faceCredits p p z z)
    (show 2≤a (z-1) by have := above (by omega : 1<z-1);omega)
  have hh' := h.face_joint hz hs hf hh
  unfold k originRepeatedCut at *
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_threat
