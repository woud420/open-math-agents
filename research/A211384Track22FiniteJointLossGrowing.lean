import A211384Track22FiniteJointLossCount

/-!
# Uniform obstruction by many different primes or one power larger than any prescribed polynomial
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointGrowing (p q z k c u : Nat) :=
  ∃ d, JointMass p q z k (jointMain z k) (jointOther z) c u 405504 d ∧
  ∃ o, o≤2 ∧ ∃ l⊆d.primeFactors,
    (∀ t∈l,JointLocation p q z k (jointMain z k) (jointOther z) c u 405504 t
      (d.factorization t) o) ∧
    a (z-1)<(∏ t∈l,jointQuart d t)^768 ∧
    (∏ t∈l,jointQuart d t)∣d ∧
    (∏ t∈l,jointQuart d t)∣(if o=0 then multiplier (p*q*z) else lossDiv p q z) ∧
    ∀ m, jointLog z<540672*m*jointBits z*l.card ∨ ∃ t∈l,z^m<jointQuart d t

theorem joint_growing_uniform (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      JointGrowing p q z k c u := by
  obtain ⟨w,hw⟩ := joint_places_uniform k d u m hk
  obtain ⟨v,hv⟩ := joint_scale_uniform k 1 hk (by decide)
  refine ⟨w+v,?_⟩
  intro p q z c h hz hp hs hf hh hc ht
  obtain ⟨r,hr,o,ho,l,hl,ha,hb,hd,he⟩ := hw _ _ _ _ h (by omega) hp hs hf hh hc ht
  exact ⟨r,hr,o,ho,l,hl,ha,hb,hd,he,fun m=>
    joint_power_count h (hv _ _ _ (by omega) hp hp).1 m hb⟩

theorem joint_growing_descent (k d u m : Nat) (hk : 0<k) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → 2*p+1≤2^k → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) → 0<c → c≤d*z^m →
      ¬JointGrowing p q z k c u → FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_growing_uniform k d u m hk
  refine ⟨w+27,?_⟩
  intro p q z c h hz hp hn hs hh hc ht he
  exact h.test_descent (by omega) hn fun hf=>he (hw _ _ _ _ h (by omega) hp hs hf hh hc ht)

end A211384Rounding
#print axioms A211384Rounding.joint_growing_uniform
#print axioms A211384Rounding.joint_growing_descent
