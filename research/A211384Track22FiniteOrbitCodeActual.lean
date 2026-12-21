import A211384Track22FiniteOrbitCodeOrient

/-!
# Two genuine multiplier sites cover the quotient up to chain loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_code_actual (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2) :
    ∃ u v x y, Nat.Prime u ∧ Nat.Prime v ∧ u≠v ∧
      (residual (Q q z) t).primeFactors={u,v} ∧ OrbitCodePair q z t b u v x y := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hh' := Nat.mul_le_mul_right (a (z-1)) (Nat.le_mul_of_pos_right t (orbit_code_loss z b))
  obtain ⟨_,_,_,_,_,_,_,_,u,v,j,k,hu,hv,hn,hj,hk,he,hf',_⟩ :=
    h.orbit_final_double hz hs hf hh hi hp hq hw ht hd (lt_of_le_of_lt hh' hl)
  have hh₀ := Nat.pos_of_dvd_of_pos (residual_dvd _ t) (q_pos hq' hz')
  have hd' : ({u,v} : Finset Nat)⊆(residual (Q q z) t).primeFactors := by
    intro d ht'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
    rcases ht' with rfl|rfl
    · apply Nat.mem_primeFactors.mpr
      refine ⟨hu,dvd_trans (dvd_pow_self d hj.ne') ?_,hh₀.ne'⟩
      rw [←he];exact residual_dvd ..
    apply Nat.mem_primeFactors.mpr
    refine ⟨hv,dvd_trans (dvd_pow_self d hk.ne') ?_,hh₀.ne'⟩
    rw [←hf'];exact residual_dvd ..
  have he' := Finset.eq_of_subset_of_card_le hd' (by rw [Finset.card_pair hn];exact hd)
  obtain ⟨x,y,hx,hy,hx',hy',hg⟩ := orbit_code_pair h.pair.right hz' b hz'
    (Nat.dvd_refl _) ht (Finset.subset_of_eq he'.symm)
  rw [orbit_code_top hq' hz'] at hg
  have h₁ := (h.step_resets (by omega) (by omega) hs hf).2.2
  have h₂ := orbit_code_proper hq' h.base hu h₁ hx hx'
  have h₃ := orbit_code_proper hq' h.base hv h₁ hy hy'
  rcases le_total (z/x) (z/y) with ho|ho
  · exact ⟨u,v,x,y,hu,hv,hn,he'.symm,h.orbit_code_orient hz hs hf hh hi hp hq hw
      ht hl h₂ h₃ hx' hy' hg ho⟩
  rw [Nat.lcm_comm] at hg
  exact ⟨v,u,y,x,hv,hu,hn.symm,by rw [←he',Finset.pair_comm],
    h.orbit_code_orient hz hs hf hh hi hp hq hw ht hl h₃ h₂ hy' hx' hg ho⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_code_actual
