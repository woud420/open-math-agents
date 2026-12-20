import A211384Track22FiniteFourthUniform

/-!
# A uniform small-prime test and its explicit growth threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rootIndex (p z : Nat) := Nat.sqrt (Nat.log p z)+2

theorem rootIndex_size (hp : 3≤p) :
    z<(p^rootIndex p z+1)^(rootIndex p z+1) := by
  have h₁ := Nat.lt_succ_sqrt (Nat.log p z)
  apply Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega : 1<p) z)
  apply le_trans _ (Nat.pow_le_pow_left (Nat.le_succ (p^rootIndex p z)) (rootIndex p z+1))
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.le_trans h₁ (Nat.mul_le_mul (by unfold rootIndex;omega) (by unfold rootIndex;omega))

theorem Peak.root_effective (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hl : i=Nat.log 2 (Nat.sqrt z)) (hj : j=Nat.log 2 i+1) (hj' : 12≤j)
    (ht : (Nat.log 2 z+1)*(2*b)*(352*j)≤ i^2) :
    RootSource p z (rootIndex p z) b := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p)
    (Nat.zero_lt_of_lt h.pair.right.large))
  refine h.root_unbounded hz hs hf hh hp (by unfold rootIndex;omega) ?_ (rootIndex_size hp)
  apply h.before.root_dilation h.base hn hl hj hj'
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le _) _)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  rw [Nat.mul_assoc] at ht
  exact Nat.pow_le_pow_right (by decide) ht

theorem root_uniform_descent (b : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 3≤p → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      (∀ r∈z.primeFactors,r≠p → r≤p^rootIndex p z → spanRisePart p z r≤r^b) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := root_uniform_source b
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hc hs hh hm
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,hn,hv,ht⟩ := hw _ _ _ (rootIndex p z) h (by omega) hp
    (by unfold rootIndex;omega) (rootIndex_size hp) hs hf hh
  exact Nat.not_lt_of_ge (hm r hr hn hv) ht

end A211384Rounding
#print axioms A211384Rounding.rootIndex_size
#print axioms A211384Rounding.Peak.root_effective
#print axioms A211384Rounding.root_uniform_descent
