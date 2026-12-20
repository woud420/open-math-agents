import A211384Track22FiniteJointLossTern

/-!
# The product of five doubled ternary charges after two resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointTernCost (x r s t u v : Nat) :=
  jointTernQ x r*jointTernQ x s*jointTernQ x t*jointTernQ x u*jointTernQ x v

theorem joint_tern_cover (hx : 0<x) (ho : ¬2∣3*x) (hm : a (3*x)=modulus (3*x))
    (ha : a (2*(3*x))=modulus (2*(3*x))) :
    a (2*(3*x))≤(∏ r∈(3*x).primeFactors.erase 3,jointTernQ x r)*a (2*x) := by
  have hu : ∀ t y, IsPrime t → 3*x=t*y → a (2*y)∣
      (∏ r∈(3*x).primeFactors.erase 3,jointTernQ x r)*a (2*x) := by
    intro t y ht hy
    by_cases he : t=3
    · rw [he] at hy
      rw [show y=x by omega]
      exact Nat.dvd_mul_left ..
    have hh := Finset.mem_erase.mpr ⟨he,Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp ht,⟨y,hy⟩,by omega⟩⟩
    have hd := (joint_tern_any ho hh).dvd
    have hv : y=3*(x/t) := by
      apply Nat.mul_left_cancel (Nat.zero_lt_of_lt ht.large)
      rw [Nat.mul_left_comm t, Nat.mul_div_cancel' hd,hy]
    rw [hv,Nat.mul_left_comm 2,←quot 3 (2*(x/t))]
    exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (jointTernQ x) hh)
      (divides (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd)))
  have hv := end_cover_dvd twoPrime (by omega : 1<3*x) hu
  rw [multiplier,multiplier,ha,hm,Nat.div_self (modulus_pos _),
    Nat.div_self (modulus_pos _),Nat.one_mul,←ha] at hv
  exact Nat.le_of_dvd (Nat.mul_pos (Finset.prod_pos fun _ hr=>
    joint_tern_q_pos (joint_tern_any ho hr)) (positive (by omega))) hv

theorem joint_tern_sort (ho : ¬2∣3*x) (hc : ((3*x).primeFactors.erase 3).card=5) :
    ∃ r s t u v, JointTern x r ∧ JointTern x s ∧ JointTern x t ∧ JointTern x u ∧
      JointTern x v ∧ r<s ∧ s<t ∧ t<u ∧ u<v ∧
      (∏ i∈(3*x).primeFactors.erase 3,jointTernQ x i)=jointTernCost x r s t u v := by
  let e := (3*x).primeFactors.erase 3
  let f := e.orderEmbOfFin hc
  have hf : ∀ i : Fin 5, JointTern x (f i) :=
    fun i=>joint_tern_any ho (e.orderEmbOfFin_mem hc i)
  refine ⟨f 0,f 1,f 2,f 3,f 4,hf _,hf _,hf _,hf _,hf _,f.strictMono (by decide),
    f.strictMono (by decide),f.strictMono (by decide),f.strictMono (by decide),?_⟩
  change (∏ i∈e,jointTernQ x i)=_
  have hh : Finset.univ.image f=e := Finset.image_orderEmbOfFin_univ e hc
  rw [←hh,Finset.prod_image f.injective.injOn,Fin.prod_univ_five,jointTernCost]

end A211384Rounding
#print axioms A211384Rounding.joint_tern_cover
#print axioms A211384Rounding.joint_tern_sort
