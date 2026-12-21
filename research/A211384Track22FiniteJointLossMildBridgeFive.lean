import A211384Track22FiniteJointLossMildBridgeSeven

/-!
# A list of fourteen opposite primes when five divides z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointBridgeFive (q : Nat) :=
  q=13 ∨ q=17 ∨ q=19 ∨ q=23 ∨ q=29 ∨ q=31 ∨ q=41 ∨ q=43 ∨ q=47 ∨
  q=53 ∨ q=67 ∨ q=71 ∨ q=73 ∨ q=97

theorem joint_bridge_five (hq : IsPrime q) (hl : 13≤q)
    (he : q<35 ∨ (39≤q ∧ q<55) ∨ (65≤q ∧ q<77) ∨ (91≤q ∧ q<99) ∨ (117≤q ∧ q<121)) :
    JointBridgeFive q := by
  have h₀ := prime_iff.mp hq
  have h₁ : ¬2∣q := odd_prime_not_even hq (by omega)
  have h₂ : ¬3∣q := fun hd=>by have := (Nat.dvd_prime h₀).mp hd;omega
  have h₃ : ¬5∣q := fun hd=>by have := (Nat.dvd_prime h₀).mp hd;omega
  have h₄ : ¬7∣q := fun hd=>by have := (Nat.dvd_prime h₀).mp hd;omega
  have h₅ : 13≤q ∧ q≤120 := by omega
  unfold JointBridgeFive
  rcases he with h|⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> interval_cases q <;> first | contradiction | decide

theorem JointOrbit.bridge_five (o : JointOrbit z 5 7 11 13 17 19) (hq : q<40756) :
    q+26≤z := by
  obtain ⟨x,hx,hz'⟩ := o.decomp
  rw [hz']
  exact le_trans (by omega : q+26≤40782) (le_trans
    (by decide : 40782≤5*(7*(11*(13*(17*(19*1))))))
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left 13
      (Nat.mul_le_mul_left 17 (Nat.mul_le_mul_left 19 hx)))))))

theorem Peak.joint_bridge_five (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) :
    JointBridgeFive q := by
  obtain ⟨p,r,s,t,u,v,o,_,hl,_⟩ := h.joint_mild_gap hz hs hf hh hd ho hc
  have hm := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h₅,by omega⟩
  rw [o.hset] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have h₀ := o.hl
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₆ := o.hv
  obtain rfl : p=5 := by omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.joint_fold_exact hz hs hf hh o
  have ht : JointOrbitPoint z 7 := ⟨(joint_orbit_factor o.fr).dvd,by decide,by decide⟩
  have hs' : JointOrbitPoint z 11 := ⟨(joint_orbit_factor o.fs).dvd,by decide,by decide⟩
  have hr : JointOrbitPoint z 13 := ⟨(joint_orbit_factor o.ft).dvd,by decide,by decide⟩
  have hb := h.joint_fold_limit hz hs hf hh ho hc h₅
  exact A211384Rounding.joint_bridge_five h.pair.right hl
    (h.joint_bridge_seven hz hs hf hh hd ho hc hr hs' ht (o.bridge_five hb))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bridge_five
