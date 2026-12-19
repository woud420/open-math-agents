import A211384Track22WideSecond

/-!
# A nonreset at a second peak from a single prime power quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem reset_other (hr : IsPrime r) (hx : 1<x) (ha : a (r*x)=modulus (r*x)) :
    ∃ s d, IsPrime s ∧ r≠s ∧ x=s*d := by
  by_cases he : ∃ s, IsPrime s ∧ r≠s ∧ s∣x
  · obtain ⟨s,hs,hi,d,hd⟩ := he
    exact ⟨s,d,hs,hi,hd⟩
  have hc : cover r r x := by
    intro d hd ht
    obtain ⟨s,hs,hv⟩ := prime_factor hd
    have hh : r=s := Classical.byContradiction fun hi=>he ⟨s,hs,hi,Nat.dvd_trans hv ht⟩
    exact .inl (by rwa [hh])
  rw [←pitch hr.large (by omega),modulus_repeated hr (by omega) hc,Nat.one_mul] at ha
  have hi := lt_index hr.large (by omega : 0<x)
  have := gap (Nat.le_of_lt hi)
  omega

theorem Peak.second_exit (h : Peak p q z) (hc : ¬IsPrime z) (hu : hasPower (Q p z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) (hm : PreferThree p q z) (ht : ¬ThreeDistinct z)
    (hp : ¬p^2∣z) (hq : ¬q^2∣z) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ 1<x ∧ ¬IsPrime x ∧
      Peak p r (q*x) ∧ a (q*x)≠modulus (q*x) := by
  obtain ⟨ha,he,he'⟩ := h.step_resets hz hb hs hf
  have hn : p≠q := by rintro rfl;exact h.repeated hc hu he
  obtain ⟨r,x,hr,hi,hx,hz',h₁,h₂,_,h₃,hh⟩ := h.attain hc hu he
  subst z
  have hx' : ¬IsPrime x := fun hy=>h.step_loss (by omega) hr hy hb hs hf
  obtain ⟨s,d,h₄,h₅,h₆⟩ := reset_other hr hx ha
  subst x
  have hd := prime_complement h₄ hx' hx
  have hpd : ¬p∣d := by
    intro hd'
    have : p=s := by
      apply Classical.byContradiction
      intro hps
      exact ht ⟨r,s,p,hr,h₄,h.pair.left,h₅,hi,Ne.symm hps,Nat.dvd_mul_right ..,
        Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..),
        Nat.dvd_trans hd' (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))⟩
    apply hp
    rw [Nat.pow_two]
    exact Nat.dvd_trans (Nat.mul_dvd_mul (by rw [this];exact Nat.dvd_refl _ : p∣s) hd') (Nat.dvd_mul_left ..)
  refine ⟨r,s*d,hr,hi,rfl,hx,hx',hh,?_⟩
  by_cases hv : q∣s*d
  · have hqr : q≠r := by
      intro heq
      exact hq (by rw [Nat.pow_two];exact Nat.mul_dvd_mul (by rw [heq];exact Nat.dvd_refl _) hv)
    have hc' := covered_reset h.pair.right hr (by omega : 0<s*d)
      (by
        intro i h₇ h₈
        obtain ⟨t,ht',hd'⟩ := prime_factor h₇
        by_cases h₉ : t=q
        · exact .inl (by rwa [←h₉])
        by_cases h₁₀ : t=r
        · exact .inr (by rwa [←h₁₀])
        exact False.elim (ht ⟨q,r,t,h.pair.right,hr,ht',hqr,Ne.symm h₉,Ne.symm h₁₀,
          Nat.dvd_trans hv (Nat.dvd_mul_left ..),Nat.dvd_mul_right ..,Nat.dvd_trans hd' h₈⟩)) he'
    exact False.elim (h₃ (Nat.dvd_trans hc' (residual_dvd ..)))
  exact second_if_away h hr h₄ hd h₅ (by omega) hn h₁ hh ha he' hm ht hpd hv

end A211384Rounding
#print axioms A211384Rounding.reset_other
#print axioms A211384Rounding.Peak.second_exit
