import A211384Track22FiniteJointLossMildBridgeDouble

/-!
# Projecting the predecessor twice across a fractional row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_bridge_chain {X A B Y K : Nat} (h₁ : 0<A) (h₂ : K*A≤B) (h₃ : X*B≤Y*A) :
    K*X≤Y := by
  apply Nat.le_of_mul_le_mul_right _ h₁
  rw [Nat.mul_comm K X,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left X h₂).trans h₃

theorem Prior.joint_bridge_pre (h : Prior n) (hz : 2869≤z) (_hx : 0<x) (hn : 30*z≤n)
    (hs : 13*x=71*z) (ht : 5*y=71*z) :
    Q 2 (z-1)^2*a x≤a (2*y) := by
  have hz' : 1<z-1 := by clear hs ht;omega
  have hz₂ : z-1+1=z := by clear hs ht;omega
  have h₁ := h.origin_join (by decide : 0<2) hz' (by decide : 0<3)
    (.inr (by decide)) (le_refl (3*(z-1))) (by clear hs ht;omega : 2*(3*(z-1))≤7*(z-1)) (by clear hs ht;omega)
  have h₂ := h.origin_join (by decide : 0<2) hz' (by decide : 0<7)
    (.inr (by decide)) (le_refl (7*(z-1))) (show 2*(7*(z-1))≤2*(7*(z-1)) from le_refl _) (by clear hs ht;omega)
  have h₃ := le_trans (Nat.mul_le_mul_left _ h₁) h₂
  rw [←Nat.mul_assoc,←Nat.pow_two] at h₃
  have h₄ : a x*a (2*(7*(z-1)))≤a (2*y-1)*a (3*(z-1)) := h.span_cover (by decide : 0<2) (by decide : 0<5) (by decide)
    (by linarith only [hz,hs] : 2<x) (by linarith only [hz'] : 0<2*(7*(z-1)))
    (by linarith only [hz,hs,hz₂] : x≤2*(3*(z-1))) (by linarith only [hz'])
    (by linarith only [hz,hs,ht] : 5*x+2*5≤2*y) (by linarith only [ht,hz₂,hz]) (by linarith only [hn,ht,hz])
  exact joint_bridge_chain (positive (by clear hs ht;omega : 0<3*(z-1))) h₃
    (h₄.trans (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le _ _))))


theorem Peak.joint_bridge_seventy (h : Peak 2 71 z) (hz : 27≤z)
    (hs : (test 2 71 z).oneSided (a (z-1)+2)) (hf : (test 2 71 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 71 z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hr : JointOrbitPoint z 13) (hs' : JointOrbitPoint z 7) (ht : JointOrbitPoint z 5) : False := by
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₁ := h.joint_orbit_bridge hs' hr (by decide)
  have h₂ := h.joint_orbit_bridge ht hs' (by decide)
  have h₃ := h.joint_orbit_point ht
  have h₄ := h.before.joint_bridge_pre h₀ (Nat.mul_pos (by decide : 0<71)
    (Nat.div_pos (by omega : 13≤z) (by decide))) (by omega)
    (by rw [Nat.mul_left_comm,←hr.ind]) (y:=71*(z/5)) (by rw [Nat.mul_left_comm,←ht.ind])
  have h₅ := le_trans h₂ (Nat.mul_le_mul_left _ h₁)
  have h₆ : Q 2 (z-1)^2≤Q 2 z^3 := by
    apply Nat.le_of_mul_le_mul_right _ (hr.term h)
    exact le_trans h₄ (le_trans h₃.2 (le_trans (Nat.mul_le_mul_left _ h₅)
      (le_of_eq (by ring))))
  have hy := le_trans (by decide +kernel : 1296≤a 53) (term_mono (by omega : 53≤z-1))
  have ha := joint_mild_gap_large h₀
  have hk := le_trans (Nat.le_mul_of_pos_left (Q 2 z^2)
    (Nat.pow_pos (by omega : 0<a (Nat.sqrt z)) (n:=3))) (h.joint_orbit_power hz hs hf hh ho hc).le
  exact joint_bridge_power hy hd h₆ hk

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bridge_seventy
