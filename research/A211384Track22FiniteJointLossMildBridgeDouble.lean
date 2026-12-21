import A211384Track22FiniteJointLossMildBridgeFive

/-!
# A binary drop at two different scales
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_bridge_double (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hr : JointOrbitPoint z r) (hs' : JointOrbitPoint z s) (ht : JointOrbitPoint z t)
    (hl : r≤2*s) (hu : s≤2*t)
    (hm : ¬2∣m) (hr' : q<m*r) (ht' : (2*m+1)*t≤q) (hz' : m*r≤z) : False := by
  have h₁ := h.joint_orbit_bridge hs' hr hl
  have h₂ := h.joint_orbit_bridge ht hs' hu
  have h₃ := h.joint_orbit_point ht
  have h₄ : q*(z/r)≤m*(z-1) := by
    have h₀ := Nat.mul_le_mul_right (z/r) hr'
    rw [Nat.succ_mul,Nat.mul_assoc m,←hr.ind] at h₀
    have h₅ := Nat.le_of_mul_le_mul_right
      (le_trans hz' (le_of_eq (hr.ind.trans (Nat.mul_comm ..)))) hr.pos
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have h₅ := Nat.mul_le_mul_right (z/t) ht'
  rw [Nat.mul_assoc,←ht.ind,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₅
  have h₆ : (2*m+1)*(z-1)≤q*(z/t) := by
    rw [Nat.succ_mul (2*m), Nat.mul_assoc,Nat.mul_sub m,Nat.mul_one]
    omega
  have ha := h.before.origin_join (by decide : 0<2) (by omega : 1<z-1)
    (by omega : 0<m) (.inr hm) h₄ (by rw [Nat.succ_mul (2*m),Nat.mul_assoc];omega :
      2*(m*(z-1))≤(2*m+1)*(z-1)) (by omega)
  have hb := h.before.origin_join (by decide : 0<2) (by omega : 1<z-1)
    (by omega : 0<2*m+1) (.inr (by omega)) (le_refl ((2*m+1)*(z-1))) (Nat.mul_le_mul_left 2 h₆) h₃.1
  have h₇ := le_trans (Nat.mul_le_mul_left _ ha) (le_trans hb h₃.2)
  rw [←Nat.mul_assoc,←Nat.pow_two] at h₇
  have h₈ := le_trans h₂ (Nat.mul_le_mul_left _ h₁)
  have h₉ : Q 2 (z-1)^2≤Q 2 z^3 := by
    apply Nat.le_of_mul_le_mul_right _ (hr.term h)
    exact le_trans h₇ (le_trans (Nat.mul_le_mul_left _ h₈)
      (le_of_eq (by ring)))
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hy := le_trans (by decide +kernel : 1296≤a 53) (term_mono (by omega : 53≤z-1))
  have ha := joint_mild_gap_large h₀
  have hk := le_trans (Nat.le_mul_of_pos_left (Q 2 z^2)
    (Nat.pow_pos (by omega : 0<a (Nat.sqrt z)) (n:=3))) (h.joint_orbit_power hz hs hf hh ho hc).le
  exact joint_bridge_power hy hd h₉ hk

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bridge_double
