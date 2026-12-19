import A211384Track22WideGap
import A211384Track22FiniteRoom

/-!
# Descent from mixed differences and from the two prime power bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

def MixedGap (p r s x : Nat) :=
  let u := Q p (r*(s*x))
  let v := Q p (r*x)
  let w := Q p (s*x)
  v+w+Nat.gcd (u-v) (u-w)≤u+Q p x

theorem Widest.mixed (hm : Widest p q (r*(s*x))) (h : Peak p q (r*(s*x)))
    (k : FaceCase p q r s x) (hc : ¬ThreeDistinct (r*(s*x)))
    (ho : p≠2 ∨ r≠2) (hl : s<q)
    (he : a (p*(r*(s*x)))=modulus (p*(r*(s*x)))) :
    MixedGap p r s x := by
  have hr := k.left.large
  have hs := k.right.large
  have hx := k.positive
  have hi := k.lt
  have h₁ := lt_index hr (by omega : 0<x)
  have h₂ := lt_index hs (by omega : 0<x)
  have hh := (h.chain k.left ho (by omega)).1
  have hv := hm.strict h k.left (by omega) ho (by omega)
  have ht := k.first_product h
  have hz := h.base
  have hp := h.pair.left
  apply wide_mixed _ (by omega) ht
  · apply pays_dvd hp (by omega) he
    intro t d h₃ _ h₄
    by_cases h₅ : t=r
    · subst t
      rw [←Nat.mul_left_cancel (by omega : 0<r) h₄]
      exact Nat.dvd_lcm_right ..
    have h₆ : t=s := by
      apply Classical.byContradiction
      intro h₇
      exact hc ⟨r,s,t,k.left,k.right,h₃,by omega,by omega,by omega,Nat.dvd_mul_right ..,
        Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..),⟨d,h₄⟩⟩
    subst t
    rw [Nat.mul_left_comm r s] at h₄
    rw [←Nat.mul_left_cancel (by omega : 0<s) h₄]
    exact Nat.dvd_lcm_left ..
  rw [Nat.mul_left_comm r s] at h hm ⊢
  exact Nat.lt_of_le_of_lt (h.chain k.right (by omega) (by omega)).1
    (hm.strict h k.right (by omega) (by omega) hl)


theorem wide_failure (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hf : ¬(test p q z).fits (a (z-1)+2)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have he : ¬(test p q z).fits (proposal a z 1 z) := by
    rwa [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]
  exact ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,he⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) he⟩

theorem Widest.earlier (hm : Widest p q z) (h : Peak p q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (ht : (hasPower (Q p z) ∧ z<4*q) ∨
      (hasPower (Q p z) ∧ hasPower (Q q z) ∧ z<2*(p*q)) ∨
      (∃ b, 0<b ∧ b<Q p z ∧ PaysDifferences p z b)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply wide_failure h hz hc
  intro hf
  have hc' : ¬IsPrime z := fun hi=>hc (prime_iff.mp hi)
  rcases ht with ⟨hu,hl⟩|⟨hu,hv,hl⟩|⟨b,hb,hl,hd⟩
  · exact Nat.not_le_of_lt hl (hm.power_size h hc' hu (by omega) (by omega) hs hf)
  · exact Nat.not_le_of_lt hl (hm.two_size h hc' hu hv (by omega) (by omega) hs hf)
  exact Nat.not_le_of_lt hl (Nat.le_of_dvd hb (pays_dvd h.pair.left (by omega)
    (h.step_resets (by omega) (by omega) hs hf).2.1 hd))

theorem Widest.mixed_earlier (hm : Widest p q (r*(s*x))) (h : Peak p q (r*(s*x)))
    (hz : 26≤r*(s*x)) (hc : ¬ThreeDistinct (r*(s*x)))
    (hr : IsPrime r) (ht : IsPrime s) (hi : r<s) (hx : 1<x)
    (ho : p≠2 ∨ r≠2) (hl : s<q)
    (hs : (test p q (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hv : ¬MixedGap p r s x) :
    FailedComposite p q (r*(s*x)) ∧ Earlier (p*q*(r*(s*x))) := by
  have hr' := hr.large
  have hs' := ht.large
  have hh := lt_index hs' (by omega : 0<x)
  have hu := lt_index hr' (by omega : 0<s*x)
  apply wide_failure h hz
  · intro hp
    rcases (prime_iff.mpr hp).factors (s*x) (Nat.dvd_mul_left ..) with he|he <;> omega
  intro hf
  obtain ⟨he,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  exact hv (hm.mixed h (h.face_case hr ht hi hx hc he h₁ h₂) hc ho hl h₁)

end A211384Rounding
#print axioms A211384Rounding.Widest.mixed
#print axioms A211384Rounding.wide_failure
#print axioms A211384Rounding.Widest.earlier
#print axioms A211384Rounding.Widest.mixed_earlier
