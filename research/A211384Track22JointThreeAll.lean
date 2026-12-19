import A211384Track22JointThree

/-!
# Bounding arbitrary odd multiples of three at a first loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.joint_three_links (hg : AboveTwo) (b : Nat) :
    ∃ w, 0<w ∧ ∀ x, Prior (2*(3*x)) → ¬2∣x → JointLow b (3*x) → Links 3 x w := by
  obtain ⟨t,ht⟩ := hg.near_tripling b
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  let c := a (3*(t+v+5))
  refine ⟨1+b^5+c*c,by omega,?_⟩
  intro x h ho hc d y hd hy hl
  have hp : 0<x := by omega
  have hi := Nat.pos_of_dvd_of_pos hd.dvd hp
  by_cases hs : d<t+v+5
  · have hh := bounded_transfer (p:=3) hi (by omega : d≤t+v+5)
    have hm := Nat.mul_le_mul hh hh
    have he := Nat.le_mul_of_pos_right (1+b^5+c*c)
      (q_pos (by decide : 0<3) (by omega : 0<y))
    unfold c at *
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right (Q 3 y) (by omega : b^5≤1+b^5+c*c))
  rcases hy with hy|rfl
  · have ha := hc.three hd.dvd (hd.lt hp) ho h
    have hb := hc.three hy.dvd (hy.lt hp) ho h
    have h₁ := ha.base_low (by omega)
    have h₂ := hb.base_low (by omega)
    have hn := hb.below
    have ht' : 2*d<y := Nat.lt_of_not_ge fun he =>
      hv _ (3*d) (3*y) h (by omega) (by have := ha.odd;have := hb.odd;omega)
        (by omega) hn ha.low hb.low
    rcases hd.separation hy hp ho hl with ⟨h₅,h₆⟩|h₅|h₅
    · exact ht _ d y h (by omega) h₅ h₆ hl hn h₁ h₂ ha.low hb.low
    · have hh : 6*d<y := Nat.lt_of_not_ge fun he =>
        hv _ (3*d) y h (by omega) h₅ (by omega) (by omega) ha.low h₂
      exact h.amplify (by omega) (by omega) hn h₁ ha.low (by omega)
        hb.low (windows_wide (by omega) (.inl (by omega)))
    exact False.elim (hv _ y (3*d) h (by omega) h₅ (by omega) (by omega) h₂ ha.low)
  exact h.joint_three (by omega) ho hd hc

theorem AboveTwo.joint_three_all (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ x, Prior (2*(3*x)) → ¬2∣x → JointLow b (3*x) →
      a (3*x)≤c*modulus (3*x) → x<w := by
  obtain ⟨D,hp,hh⟩ := hg.joint_three_links b
  obtain ⟨u,hu,_,hv⟩ := hg.links b
  obtain ⟨w,hw⟩ := hg.deletion_size threePrime (by decide) c (D+u) (by omega)
  refine ⟨w,?_⟩
  intro x h ho hc hm
  apply hw _ (all_links (by omega) ?_) hm
  intro d hd i j hi hj hl
  by_cases hs : d=x
  · subst d
    exact Nat.le_trans (hh _ h ho hc i j hi hj hl) (Nat.mul_le_mul_right _ (by omega))
  have := Nat.le_of_dvd (by omega : 0<x) hd
  exact Nat.le_trans (hv _ _ (hc.three hd (by omega) ho h) i j hi hj hl)
    (Nat.mul_le_mul_right _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.joint_three_links
#print axioms A211384Rounding.AboveTwo.joint_three_all
