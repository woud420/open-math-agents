import A211384Track22FiniteJointLossMildResetChain

/-!
# A bound for a first deletion that resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_reset_rows (he : (5*(7*x)).primeFactors={5,7,11,13,17,19}) :
    11∣x ∧ 13∣x ∧ 17∣x ∧ 19∣x := by
  have hd {r : Nat} (hr : r∈(5*(7*x)).primeFactors) (hl : 11≤r) : r∣x := by
    obtain ⟨hr,ht,_⟩ := Nat.mem_primeFactors.mp hr
    exact (hr.dvd_mul.mp ((hr.dvd_mul.mp ht).resolve_left
      (fun hg=>by have := Nat.le_of_dvd (by decide : 0<5) hg;omega))).resolve_left
      (fun hg=>by have := Nat.le_of_dvd (by decide : 0<7) hg;omega)
  exact ⟨hd (by rw [he];decide) (by decide),hd (by rw [he];decide) (by decide),
    hd (by rw [he];decide) (by decide),hd (by rw [he];decide) (by decide)⟩

theorem Peak.joint_reset_paid (h : Peak 2 q (5*(7*x))) (hz : 27≤5*(7*x))
    (hs : (test 2 q (5*(7*x))).oneSided (a (5*(7*x)-1)+2)) (hf : (test 2 q (5*(7*x))).fits (a (5*(7*x)-1)+2))
    (hh : a (5*(7*x)-1)<2*(slots 2 q (5*(7*x))+1))
    (hd : Q 2 (5*(7*x))*a (5*(7*x)-1)<6*Q 2 (5*(7*x)-1))
    (he : (5*(7*x)).primeFactors={5,7,11,13,17,19}) (hu : q=41 ∨ q=43 ∨ q=47)
    (hm : a (q*(7*x))=modulus (q*(7*x))) (hn : ¬25∣5*(7*x))
    (hp : JointResetPaid q x) : False := by
  have hz' : 5*(7*x)-1+1=5*(7*x) := by clear * - hz;omega
  have hy := positive (by clear * - hz;omega : 0<5*(7*x)-1)
  obtain ⟨R,S,T,ha,hb,hc,hd'⟩ := h.joint_reset_chain hz hs hf hh hd he hu
  have hx : 0<x := by clear * - hz;omega
  obtain ⟨hr,hs',ht,hv⟩ := joint_reset_rows he
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hr' {r : Nat} (hr : r∣x) : 0<a (q*(x/r)) :=
    positive (Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd hx hr) (Nat.pos_of_dvd_of_pos hr hx)))
  have h₁ := joint_reset_fee he hx h.pair.right hm hn
  have h₂ := Nat.mul_div_cancel' hr
  have h₃ := Nat.mul_div_cancel' hs'
  unfold jointOrbitTerm at ha hd'
  rw [Nat.mul_div_cancel_left _ (by decide : 0<5)] at ha
  rw [←Nat.mul_assoc 5 7,Nat.mul_div_cancel_left _ (by decide : 0<35),Nat.mul_assoc 5 7] at hd'
  exact joint_reset_balance (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (hr' hr) (hr' hs')) (hr' ht)) (hr' hv)) (positive hx))
    hy h₁ ha hb hc hd' (term_mono (by rcases hu with rfl|rfl|rfl <;> linarith only [hx,h₂,hz']))
    (term_mono (by rcases hu with rfl|rfl|rfl <;> linarith only [hx,h₃,hz'])) (le_refl _) hp

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_reset_paid
