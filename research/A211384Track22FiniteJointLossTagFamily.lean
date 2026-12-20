import A211384Track22FiniteJointLossTagNew

/-!
# Irredundant cover with distinct prime bases in bilateral greedy cells
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointTagBill (z b d : Nat) := jointTagBase z b d*b^z.log2

def JointTagLine (p q z b d r t : Nat) (l : Finset Nat) :=
  IsPrime t ∧ ∃ u, 0<u ∧ ¬t^u∣b ∧ ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
    i∣z/r ∧ (∀ s∈l,s≠r → ¬i∣z/s) ∧ t^u∣originJoint p q z d i j ∧
    (t^u∣multiplier (p*q*z) ∨ t^u∣lossDiv p q z)

def JointTagLines (p q z b d : Nat) (l : Finset Nat) :=
  ∃ f : Nat → Nat, Set.InjOn f l ∧ ∀ r∈l, JointTagLine p q z b d r (f r) l

theorem joint_tag_family (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hc : 0<b) (hd : 0<d) :
    ∃ l⊆z.primeFactors.erase p, residual (requirement p q z) (jointTagBill z b d) ∣
      l.lcm (spanRisePart p z) ∧ JointTagLines p q z b d l := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hs := Nat.pos_of_dvd_of_pos (residual_dvd (requirement p q z) (jointTagBill z b d))
    (requirement_pos hp' hq' hz)
  obtain ⟨l,hl,hg,ht⟩ := joint_uniq_cover hs
    (fun _ h=>joint_tag_pos hp' (Finset.mem_erase.mp h).2) (joint_tag_cover hp hq hz ha b (jointTagBase z b d))
  have h₁ : ∀ r∈l,∃ t k,JointTagPrivate p q z b (jointTagBase z b d) r t k l := by
    intro r hr
    obtain ⟨t,k,ht',hk,_,hu,hv⟩ := ht r hr
    exact ⟨t,k,ht',hk,hu,hv⟩
  choose! f g h₂ using h₁
  refine ⟨l,hl,Nat.dvd_trans hg (Finset.lcm_mono_fun
    (fun _ h=>joint_tag_dvd hp' (Finset.mem_erase.mp (hl h)).2)),f,?_,?_⟩
  · intro r hr s hs' he
    exact by_contra fun h=>(h₂ r hr).different (h₂ s hs') hr hs' h he
  intro r hr
  have ht' := (h₂ r hr).1
  obtain ⟨i,j,hi,hj,hi',he,h₃,h₄,h₅,h₆⟩ := (h₂ r hr).cell hp hq hz hb hc hd hl hr
  refine ⟨ht',b.factorization (f r)+1,Nat.succ_pos _,?_,i,j,hi,hj,hi',he,?_,h₆⟩
  · rw [(prime_iff.mp ht').pow_dvd_iff_le_factorization hc.ne']
    exact Nat.not_succ_le_self _
  rw [joint_origin_exact hp' hq' hz hi.1 hj.1]
  exact Nat.dvd_gcd h₅ (Nat.dvd_gcd h₃ h₄)

end A211384Rounding
#print axioms A211384Rounding.joint_tag_family
