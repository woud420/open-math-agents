import A211384Track22FiniteGreedyOriginPrefix

/-!
# Products of deep debits and all shallow credits
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_face_outside (hp : 0<p) (hz : 0<z) (q k : Nat) :
    (∏ i∈facePrefix z z \ originLayer z k,faceDebit p q z i)∣originPurse p z 1 k := by
  have hv := positive hz
  have hm : 0<originPurse p z 1 k := origin_purse_pos hp hz _ _
  let s := facePrefix z z \ originLayer z k
  have hh : ∀ i∈s,a (p*i)∣originPurse p z 1 k*a z := by
    intro i hi
    obtain ⟨hi',he⟩ := Finset.mem_sdiff.mp hi
    simpa only [Nat.mul_one] using
      origin_purse_covers hp hz ((face_mem hz).mp hi').1 he 1
  have ht := (origin_face_prefix hp hz (Nat.mul_pos hm hv) (Nat.dvd_mul_left ..) hh z q).2
  rw [Finset.inter_eq_right.mpr (show s⊆facePrefix z z from Finset.sdiff_subset)] at ht
  exact Nat.dvd_of_mul_dvd_mul_right hv ht

theorem origin_face_grid_sub (hz : 0<z) (k : Nat) : originLayer z k⊆facePrefix z z := by
  intro i hi
  exact (face_mem hz).mpr ⟨origin_layer_row hz hi,(origin_layer_row hz hi).2.1⟩

theorem origin_face_ratio (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hc : ∀ i∈originLayer z k,faceDebit p q z i≤b*faceCredit p q z i) :
    faceDebits p q z z≤originPurse p z 1 k*b^(originLayer z k).card*faceCredits p q z z := by
  have hv : 0<faceCredits p q z z := face_credits_pos hp hq hz
  have hh := Finset.prod_le_prod' hc
  rw [Finset.prod_mul_distrib,Finset.prod_const] at hh
  have ht := Nat.le_of_dvd hv (Finset.prod_dvd_prod_of_subset _ _ _
    (origin_face_grid_sub hz k))
  have hu := Nat.le_of_dvd (origin_purse_pos hp hz _ _) (origin_face_outside hp hz q k)
  rw [faceDebits,←Finset.prod_sdiff (origin_face_grid_sub hz k),Nat.mul_assoc]
  exact Nat.mul_le_mul hu (le_trans hh (Nat.mul_le_mul_left _ ht))

theorem Peak.origin_face_jump (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hb : 0<b) (he : (4*b^originBoxes p s)^4≤a (z-1)) :
    ∃ i∈originLayer z (originRadius p s), b*faceCredit p q z i<faceDebit p q z i := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq)
  have hv' := h.before.origin_purse h.pair.left h.base hv hn ho 1
  have h₀ := positive (by omega : 0<z-1)
  have hm := h.face_joint hz hs hf hh
  by_contra! hu
  have hh' := origin_face_ratio hp hq hz' hu
  have ht := Nat.pow_le_pow_right hb (origin_layer_count hz' ho (originRadius p s))
  have hx := le_trans hh' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
  have hk := joint_surge_room he hv' (by rw [one_pow];exact h₀ : (1:Nat)^4≤a (z-1))
    (by rw [one_pow];exact h₀ : (1:Nat)^4≤a (z-1))
  rw [Nat.one_mul,Nat.mul_one] at hk
  have hi : 4*(originPurse p z 1 (originRadius p s)*b^originBoxes p s)≤a (z-1) :=
    le_trans (le_of_eq (by ac_rfl)) hk
  have hw := Nat.mul_le_mul_right (faceCredits p q z z) hi
  rw [Nat.mul_assoc] at hw
  have hj := Nat.mul_le_mul_right (faceCredits p q z z)
    (show 2≤a (z-1) by have := above (by omega : 1<z-1);omega)
  unfold originBoxes at *
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_face_ratio
#print axioms A211384Rounding.Peak.origin_face_jump
