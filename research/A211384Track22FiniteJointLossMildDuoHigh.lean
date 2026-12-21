import A211384Track22FiniteJointLossMildDuo

/-!
# The residual quotient product exceeds seven seventeenths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_duo_high (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (hq' : q≤43) (he : a (q*(z/5))≤1458*a (6*x)) (ht : 6*x<q*(z/5))
    (hu : q*(z/5)≤6*x+3) (ha : a (6*x)=modulus (6*x)) :
    jointMargin z < ∏ p∈jointMarginSet (6*x), Q 2 (3*x/p) := by
  have hj := (h.joint_margin_both hz hs hf hh hd ho hc h₅ hq he ht).2
  have hv := Nat.mul_le_mul_right (z/5) hq'
  have hv' := Nat.mul_le_mul_right (z/5) hq
  have h₅' := Nat.mul_div_cancel' h₅
  have hx : z≤x := by clear * - hu h₅' hv' hz;omega
  have hy : 2*x≤3*(z-1) := by clear * - ht h₅' hv hz;omega
  have h₁ := joint_duo_equation (by omega : 0<x) ha
  have h₂ := Nat.mul_le_mul_left (a (6*x)) (term_mono hx)
  have h₃ := le_trans h₂ (le_trans h₁ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (term_mono hy))))
  rw [show 6*x/2=3*x by omega] at hj
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hj h₃)

theorem joint_duo_point (hp : p∈jointMarginSet (6*x)) (hx : 0<x)
    (ht : 6*x<q*(z/5)) (hq : q≤43) (hl : 23≤p) :
    0<3*x/p ∧ p*(3*x/p)=3*x ∧ 17*(2*(3*x/p))≤7*z := by
  obtain ⟨ha,hb,hc⟩ := joint_margin_mem hp
  rw [show 6*x=2*(3*x) by ring] at hb
  have he := ((prime_iff.mp ha).dvd_mul.mp hb).resolve_left
    (fun h=>by have := Nat.le_of_dvd (by decide : 0<2) h;omega)
  have hi := Nat.mul_div_cancel' he
  have hj := Nat.mul_le_mul_right (3*x/p) hl
  rw [hi] at hj
  have hk := Nat.mul_le_mul_right (z/5) hq
  exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) he) (by omega),hi,by clear * - ht hk hj;omega⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_duo_high
#print axioms A211384Rounding.joint_duo_point
