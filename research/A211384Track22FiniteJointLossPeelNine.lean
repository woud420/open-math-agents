import A211384Track22FiniteJointLossPeelSquare
import A211384Track22OriginScalePeak

/-!
# A large binary slot count above two large prime powers needs nine distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_peel_binary (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hc : ¬Nat.Prime z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b) :
    ∃ x,z=15*x ∧ b≤Q 2 (5*x)*Q 2 (3*x) := by
  have hp : ReturnRough 2 z 1 := by
    intro r hr hn
    have := (Nat.mem_primeFactors.mp hr).1.two_le
    simpa using (show 2<r by omega)
  obtain ⟨r,hr,t,hh,hl,he,hu,hb⟩ := h.return_pay_pair hz hc hs hf hp hb ht hy
  obtain ⟨rfl,rfl⟩ := return_edge_binary (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1)
    (prime_iff.mpr (Nat.mem_primeFactors.mp hh).1) hl he hu
  have := (Nat.mem_primeFactors.mp hr).2.1
  have := (Nat.mem_primeFactors.mp hh).2.1
  exact ⟨z/15,by omega,by rwa [show 5*(z/15)=z/3 by omega,show 3*(z/15)=z/5 by omega]⟩

theorem Peak.joint_peel_nine (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hc : ¬Nat.Prime z) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b) :
    9≤z.primeFactors.card := by
  obtain ⟨x,hx,hb'⟩ := h.joint_peel_binary hz hs hf hc hb ht hy
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have h₂ := h.modulus_square_high hz hs hf hh
  have hm := (h.step_resets (by omega) (by omega) hs hf).1
  rw [←hm] at h₂
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  subst z
  by_contra! he
  have h₁ := h.before.joint_peel_small hn (by omega) ho hm (by omega) h₂
  omega

theorem Peak.joint_peel_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b)
    (hv : z.primeFactors.card≤8) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  exact Nat.not_lt_of_ge hv (h.joint_peel_nine hz hs hf hh hc ho hb ht hy)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_peel_binary
#print axioms A211384Rounding.Peak.joint_peel_nine
#print axioms A211384Rounding.Peak.joint_peel_descent
