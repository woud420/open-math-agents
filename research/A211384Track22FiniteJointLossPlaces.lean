import A211384Track22FiniteJointLossSplit

/-!
# Large products of distinct primes all using the same location
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointQuart (d t : Nat) := t^((d.factorization t-1)/4+1)

theorem joint_quart_dvd (hd : 0<d) (ht : t∈d.primeFactors) :
    jointQuart d t∣t^d.factorization t := by
  have he := (Nat.mem_primeFactors.mp ht).1.factorization_pos_of_dvd hd.ne'
    (Nat.mem_primeFactors.mp ht).2.1
  exact Nat.pow_dvd_pow _ (by omega)

theorem joint_quart_pos (ht : t∈d.primeFactors) : 0<jointQuart d t :=
  Nat.pow_pos (Nat.mem_primeFactors.mp ht).1.pos

theorem joint_quart_product {l : Finset Nat} (hl : l⊆d.primeFactors) (hd : 0<d) :
    (∏ t∈l,jointQuart d t)∣d := by
  apply Nat.dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun _ ht=>joint_quart_dvd hd (hl ht)))
  apply Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hl)
  rw [←Nat.prod_primeFactors_pow_factorization hd.ne']

theorem joint_quart_same {l : Finset Nat} (hl : l⊆d.primeFactors)
    (hx : 0<x) (he : ∀ t∈l,jointQuart d t∣x) :
    (∏ t∈l,jointQuart d t)∣x := by
  have hh : ∀ t∈l,t∈x.primeFactors := by
    intro t ht
    have hh := Nat.dvd_trans (dvd_pow_self t (Nat.succ_ne_zero ((d.factorization t-1)/4))) (he t ht)
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp (hl ht)).1,hh,hx.ne'⟩
  have hl' : l⊆x.primeFactors := fun _ ht=>hh _ ht
  have hg : ∀ t∈l,jointQuart d t∣t^x.factorization t := fun t ht=>
    Nat.pow_dvd_pow _ (((Nat.mem_primeFactors.mp (hl ht)).1.pow_dvd_iff_le_factorization
      hx.ne').mp (he _ ht))
  apply Nat.dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ hg)
  apply Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hl')
  rw [←Nat.prod_primeFactors_pow_factorization hx.ne']

def JointPlaces (p q z k b w c u v d : Nat) :=
  JointMass p q z k b w c u v d ∧
  ∃ o, o≤2 ∧ ∃ l⊆d.primeFactors,
    (∀ t∈l,JointLocation p q z k b w c u v t (d.factorization t) o) ∧
      a (z-1)<(∏ t∈l,jointQuart d t)^768 ∧
      (∏ t∈l,jointQuart d t)∣d ∧
      (∏ t∈l,jointQuart d t)∣(if o=0 then multiplier (p*q*z) else lossDiv p q z)

end A211384Rounding
#print axioms A211384Rounding.joint_quart_dvd
#print axioms A211384Rounding.joint_quart_pos
#print axioms A211384Rounding.joint_quart_product
#print axioms A211384Rounding.joint_quart_same
