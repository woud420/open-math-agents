import A211384Track22FiniteFourthException

/-!
# Individual power bounds for any number of earlier deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem root_front_power (hp : 0<p) (hz : 0<z)
    (he : ∀ r∈rungFront p z k,spanRisePart p z r≤r^b) :
    ∃ t, 0<t ∧ RungEarly p z k t ∧ t≤z^b := by
  refine ⟨∏ r∈rungFront p z k,spanRisePart p z r,Finset.prod_pos ?_,?_,?_⟩
  · intro r hr
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos hp (tie_mass_div (Finset.mem_filter.mp hr).1).1))
  · intro r hr hv hn
    exact (residual_spec (positive (Nat.mul_pos hp (tie_mass_div hr).1))).mp
      (Finset.dvd_prod_of_mem (spanRisePart p z) (Finset.mem_filter.mpr ⟨hr,hv,hn⟩))
  apply Nat.le_trans (Finset.prod_le_prod' he)
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd hz (Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    (Nat.prod_primeFactors_dvd z))) _

def RootSource (p z k b : Nat) :=
  ∃ r∈z.primeFactors,r≠p ∧ r≤p^k ∧ r^b<spanRisePart p z r

theorem Peak.root_source (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (h₀ : RootShort p q z k c d (z^b)) :
    RootSource p z k b := by
  unfold RootSource
  by_contra! hn
  have he : ∀ r∈rungFront p z k,spanRisePart p z r≤r^b := by
    intro r hr
    obtain ⟨hr,hv,hw⟩ := Finset.mem_filter.mp hr
    exact hn r hr hw hv
  obtain ⟨u,hu,hw,ht⟩ := root_front_power (by omega : 0<p) (by omega) he
  exact h.root_short hz hs hf hh hp h₀ hw hu ht

theorem Peak.root_source_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (h₀ : RootShort p q z k c d (z^b))
    (he : ∀ r∈z.primeFactors,r≠p → r≤p^k → spanRisePart p z r≤r^b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,hn,hv,hw⟩ := h.root_source hz hs hf hh hp h₀
  exact Nat.not_lt_of_ge (he r hr hn hv) hw

end A211384Rounding
#print axioms A211384Rounding.root_front_power
#print axioms A211384Rounding.Peak.root_source
#print axioms A211384Rounding.Peak.root_source_descent
