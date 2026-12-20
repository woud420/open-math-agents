import A211384Track22FiniteJointLossDominate

/-!
# The two terminal indices contain all composite multipliers on their respective sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMaximum (t i u : Nat) :=
  1<u ∧ ¬IsPrime u ∧ u∣i ∧ t∣multiplier u ∧
    ∀ v, 1<v → ¬IsPrime v → v∣i → t∣multiplier v → v∣u

theorem JointMaximum.unique (h : JointMaximum t i u) (h' : JointMaximum t i v) : u=v :=
  Nat.dvd_antisymm (h'.2.2.2.2 u h.1 h.2.1 h.2.2.1 h.2.2.2.1)
    (h.2.2.2.2 v h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1)

theorem Peak.joint_maximum (h : Peak p q z) (ht : IsPrime t)
    (he : ¬OriginRise p q z t) (hr : IsPrime r) (hs : IsPrime s)
    (hn : r*s=p*q) (hi : 1< i)
    (hv : 0<(requirement r s z).factorization t)
    (ha : JointFirst r z (jointFoot r s z) t ((requirement r s z).factorization t) i) :
    JointMaximum t (r*z) (r*i) := by
  have hx := hr.large
  have hu := lt_of_lt_of_le hi (Nat.le_mul_of_pos_left i (Nat.zero_lt_of_lt hx))
  have hc : ¬IsPrime (r*i) := fun h' => Nat.not_prime_mul (by omega) (by omega)
    (prime_iff.mp h')
  have hd := Nat.mul_dvd_mul_left r ha.1.2.2
  have hm := (ha.step hr ht hv).1
  refine ⟨hu,hc,hd,hm,fun v hv' hd' hj ht' =>
    h.joint_dominate ht he hu hv' hc hd' hm ht' ?_ ?_ hd hj (ha.sat hr hs ht rfl hv).le⟩
  · rw [←hn,Nat.mul_comm r s,Nat.mul_assoc]
    exact lt_index hs.large (Nat.mul_pos (Nat.zero_lt_of_lt hx) (Nat.zero_lt_of_lt h.base))
  · rw [←hn,Nat.mul_comm r s,Nat.mul_assoc]
    exact Nat.dvd_mul_left ..

variable {f g : Nat → Nat}

theorem Peak.joint_grid_max (h : Peak p q z) (hs : JointMixed z)
    (ha : JointGrid p q z t n f g) (he : ¬OriginRise p q z t) :
    Nat.lcm (f n) (g n)=z ∧ 1<f n ∧ 1<g n ∧
    JointMaximum t (p*z) (p*f n) ∧ JointMaximum t (q*z) (q*g n) ∧ p≠q := by
  have hn := ha.2.2.1
  have ht := ha.1
  have hi := ha.2.2.2.1.1 n hn (Nat.le_refl n)
  have hj := ha.2.2.2.2.1 n hn (Nat.le_refl n)
  have hd := (ha.cell h.pair.left h.pair.right (Nat.le_refl n) (Nat.le_refl n)
    (by omega)).1
  have hl := h.joint_mixed_disjoint (Nat.zero_lt_of_lt h.base) hs hi.1 hj.1 ht.large
    (Nat.dvd_trans (dvd_pow_self t (by omega : n+n-n≠0)) hd) he
  have hi₀ : 1<f n := by
    have hi' := hi.1.1
    have hj' := hj.1.2.1
    by_contra! h'
    rw [show f n=1 by omega,Nat.lcm_one_left] at hl
    omega
  have hj₀ : 1<g n := by
    have hj' := hj.1.1
    have hi' := hi.1.2.1
    by_contra! h'
    rw [show g n=1 by omega,Nat.lcm_one_right] at hl
    omega
  have h₁ := h.joint_maximum ht he h.pair.left h.pair.right rfl hi₀
    (by rwa [←ha.2.1]) (by rwa [←ha.2.1])
  have h₂ := h.joint_maximum ht he h.pair.right h.pair.left (Nat.mul_comm ..) hj₀
    (by rwa [need_symm q p,←ha.2.1]) (by rwa [need_symm q p,←ha.2.1])
  refine ⟨hl,hi₀,hj₀,h₁,h₂,?_⟩
  rintro rfl
  have hw := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt h.pair.left.large)
    (h₁.unique h₂)
  rw [hw,Nat.lcm_self] at hl
  have hj' := hj.1.2.1
  omega

end A211384Rounding
#print axioms A211384Rounding.JointMaximum.unique
#print axioms A211384Rounding.Peak.joint_maximum
#print axioms A211384Rounding.Peak.joint_grid_max
