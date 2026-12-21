import A211384Track22FiniteJointLossOrbit

/-!
# Moving a doubled quotient into the next smaller factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_orbit_join (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hm : 0<m) (ho : ¬2∣m) (hi : 2*m<r) (he : 2*m*s≤k*r) :
    Q 2 (z/r)*a (m*(z/r))≤a (k*(z/s)) := by
  obtain ⟨hx,hx'⟩ := joint_place_composite hc hr
  obtain ⟨hy,hy'⟩ := joint_place_composite hc hs
  have hh := Nat.mul_lt_mul_of_pos_right hi (by omega : 0<z/r)
  rw [hx',Nat.mul_assoc] at hh
  apply le_trans (h.origin_join (by decide) hx hm (.inr ho) (le_refl _)
    (le_refl _) (by omega)) (term_mono _)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<z)
  calc
    _ = (2*m*s)*((z/r)*(z/s)) := by rw [show (2*m*s)*((z/r)*(z/s))=2*(m*(z/r))*(s*(z/s)) by ac_rfl,hy']
    _ ≤ (k*r)*((z/r)*(z/s)) := Nat.mul_le_mul_right _ he
    _ = _ := by rw [show (k*r)*((z/r)*(z/s))=k*(z/s)*(r*(z/r)) by ac_rfl,hx']

theorem joint_orbit_carry (hr : r<s) : 2*m*r≤(2*m+1)*s :=
  Nat.mul_le_mul (by omega) hr.le

theorem JointOrbit.binary (o : JointOrbit z p r s t u v) (ha : a (2*z)=modulus (2*z)) :
    Q 2 z≤Q 2 (z/p)*(Q 2 (z/r)*(Q 2 (z/s)*(Q 2 (z/t)*(Q 2 (z/u)*(Q 2 (z/v)))))) := by
  have hp := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  let l := [z/p,z/r,z/s,z/t,z/u,z/v]
  have hl : ∀ d, d∈l ↔ Removed 2 z d := by
    intro d
    have hy {k : Nat} (hk : k∈z.primeFactors) (hn : 2<k) : Removed 2 z (z/k) :=
      ⟨k,(joint_orbit_factor hk).prime,by omega,
        (Nat.mul_div_cancel' (joint_orbit_factor hk).dvd).symm⟩
    simp only [l,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
      · exact hy o.fp (by omega)
      · exact hy o.fr (by omega)
      · exact hy o.fs (by omega)
      · exact hy o.ft (by omega)
      · exact hy o.fu (by omega)
      exact hy o.fv (by omega)
    rintro ⟨k,hk,_,he⟩
    have hd : d=z/k := by rw [he,Nat.mul_div_cancel_left _ (by have := hk.large;omega)]
    have hk' := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hk,⟨d,he⟩,o.pos.ne'⟩
    rw [o.hset] at hk'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk'
    rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hd]
  have hj := deletion_bound twoPrime o.pos hl
    (by rw [Nat.one_mul];exact ha.le : a (2*z)≤1*modulus (2*z))
  simpa only [l,fee_cons,fee_nil,Nat.mul_one,Nat.one_mul] using hj

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_orbit_join
#print axioms A211384Rounding.JointOrbit.binary
