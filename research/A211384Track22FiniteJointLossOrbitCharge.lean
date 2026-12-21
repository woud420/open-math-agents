import A211384Track22FiniteJointLossOrbitHept

/-!
# Multiplying three copies along shifted chains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_hept_end (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hm : 0<m) (ho : ¬2∣m) (hi : 2*m<r) :
    Q 2 (z/r)*a (m*(z/r))≤a (z-1) := by
  obtain ⟨hx,he⟩ := joint_place_composite hc hr
  have h₁ := Nat.mul_lt_mul_of_pos_right hi (by omega : 0<z/r)
  rw [he,Nat.mul_assoc] at h₁
  exact h.origin_join (by decide) hx hm (.inr ho) (le_refl _) (by omega) (by omega)

theorem Prior.joint_hept_self (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hm : 0<m) (ho : ¬2∣m) (hl : 2*m≤k) (hi : 2*m<r) :
    Q 2 (z/r)*a (m*(z/r))≤a (k*(z/r)) :=
  h.joint_orbit_join hc hn hr hr hm ho hi (Nat.mul_le_mul_right _ hl)

theorem Prior.joint_hept_single (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hi : 15≤r) : jointHept z r≤a (z-1) := by
  have h₁ := h.joint_hept_self hc hn hr (by decide : 0<1) (by decide)
    (by decide : 2*1≤3) (by omega)
  have h₂ := h.joint_hept_self hc hn hr (by decide : 0<3) (by decide)
    (by decide : 2*3≤7) (by omega)
  have h₃ := h.joint_hept_end hc hn hr (by decide : 0<7) (by decide) (by omega)
  rw [Nat.one_mul] at h₁
  unfold jointHept
  rw [Nat.pow_succ',Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₁) h₂)) h₃

theorem Prior.joint_hept_pair (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : 7≤r) (hj : 2*r≤s) (hm : 0<m) (ho : ¬2∣m)
    (hl : 2*s≤m*r) (hk : 4*m+2<s) :
    jointHept z r*jointHept z s≤a (z-1)^2 := by
  have h₁ := h.joint_hept_self hc hn hr (by decide : 0<1) (by decide)
    (by decide : 2*1≤3) (by omega)
  have h₂ := h.joint_hept_end hc hn hr (by decide : 0<3) (by decide) (by omega)
  have h₃ := h.joint_orbit_join hc hn hs hr (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*r≤1*s)
  have h₄ := h.joint_orbit_join hc hn hr hs (by decide : 0<1) (by decide)
    (by omega) (by omega : 2*1*s≤m*r)
  have h₅ := h.joint_hept_self hc hn hs hm ho (by omega : 2*m≤2*m+1) (by omega)
  have h₆ := h.joint_hept_end hc hn hs (by omega : 0<2*m+1) (by omega) (by omega)
  simp only [Nat.one_mul] at h₁ h₃ h₄
  have h₇ := le_trans (Nat.mul_le_mul_left _ h₁) h₂
  have h₈ := le_trans (Nat.mul_le_mul_left _
    (le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h₃) h₄)) h₅)) h₆
  unfold jointHept
  rw [Nat.pow_two]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul h₇ h₈)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_single
#print axioms A211384Rounding.Prior.joint_hept_pair
