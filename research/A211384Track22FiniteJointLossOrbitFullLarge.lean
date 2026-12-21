import A211384Track22FiniteJointLossOrbitFullLast

/-!
# Every prime is bounded by twice the sixth power of the least
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_full_large (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card=7) (hy : a (z-1)^11<a (2*z)^3) :
    ¬3∣z ∧ ∃ p∈z.primeFactors, ∀ i∈z.primeFactors,p≤ i ∧ i<2*p^6 := by
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  have h₃ : ¬3∣z := by
    rintro ⟨x,rfl⟩
    have hx := (h.span_double_six (by omega) ho hs hf hh).minimum (by omega)
    have h₁ := h.before.joint_full_three hn (by omega) ho hm ha hc
    have h₂ := Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (by decide : 0<8)) 2) h₁) 3
    have h₄ := Nat.pow_lt_pow_left hy (by decide : (2:Nat)≠0)
    rw [←Nat.pow_mul,←Nat.pow_mul] at h₂ h₄
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (positive (by omega)) (by decide : 7*3≤11*2))
      (lt_of_lt_of_le h₄ h₂)
  obtain ⟨p,r,s,t,u,v,w,o⟩ := joint_full_sort ho h₃ hc
  have hx : w<2*p^6 := Nat.lt_of_not_ge fun hj=>
    Nat.not_lt_of_ge (h.before.joint_full_last o hn hm ha hj) hy
  refine ⟨h₃,p,o.fp,?_⟩
  intro i hi
  have hp := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have hw := o.hw
  rw [o.hset] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  omega

theorem Peak.joint_full_upper (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card=7) (hy : a (z-1)^11<a (2*z)^3)
    (hi : i∈z.primeFactors) (hb : i≤b) : ∀ r∈z.primeFactors, r≤2*b^6 := by
  obtain ⟨_,p,_,hp⟩ := h.joint_full_large hz hs hf hh ho hc hy
  exact fun r hr=>le_trans (hp r hr).2.le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans (hp i hi).1 hb) _))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_full_large
#print axioms A211384Rounding.Peak.joint_full_upper
