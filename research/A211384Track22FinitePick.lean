import A211384Track22WideApart
import A211384Track22FiniteSecond

/-!
# A single preferred test at the first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Favored.mixed (hm : Favored p q (r*(s*x))) (h : Peak p q (r*(s*x)))
    (k : FaceCase p q r s x) (hc : ¬ThreeDistinct (r*(s*x)))
    (hz' : 24≤r*(s*x)) (hb : 0<b) (ho' : (test p q (r*(s*x))).oneSided b)
    (hf : (test p q (r*(s*x))).fits b)
    (hp' : ¬p∣r*(s*x)) (hq' : ¬q∣r*(s*x))
    (he : a (p*(r*(s*x)))=modulus (p*(r*(s*x)))) :
    MixedGap p r s x := by
  have hr := k.left.large
  have hs := k.right.large
  have hx := k.positive
  have hi := k.lt
  have h₁ := lt_index hr (by omega : 0<x)
  have h₂ := lt_index hs (by omega : 0<x)
  have ho : p≠2 ∨ r≠2 := by
    have : p≠r := fun he=>hp' (by rw [he];exact Nat.dvd_mul_right ..)
    omega
  have hh := (h.chain k.left ho (by omega)).1
  have hv := h.apart_strict hm k.left k.right (by omega) hx hz' hb ho' hf hc hp' hq'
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
  rw [Nat.mul_left_comm r s] at h hm hz' ho' hf hc hp' hq' ⊢
  exact Nat.lt_of_le_of_lt (h.chain k.right (by omega) (by omega)).1
    (h.apart_strict hm k.right k.left (by omega) hx hz' hb ho' hf hc hp' hq')

def StrictDeletions (p q z : Nat) :=
  ¬p∣z ∧ ¬q∣z ∧ ¬hasPower (Q p z) ∧ ¬hasPower (Q q z) ∧
  ∀ r s x, IsPrime r → IsPrime s → r<s → 1<x → z=r*(s*x) →
    Q p (q*(s*x))<Q p z ∧ Q q (p*(s*x))<Q q z ∧
    Q p (q*(r*x))<Q p z ∧ Q q (p*(r*x))<Q q z ∧ MixedGap p r s x ∧ MixedGap q r s x

theorem Favored.strict_deletions (hm : Favored p q z) (h : Peak p q z)
    (hz : 24≤z) (hc : ¬IsPrime z) (hb : 0<b) (ho : (test p q z).oneSided b)
    (hf : (test p q z).fits b)
    (ht : ¬ThreeDistinct z) (hp : ¬p^2∣z) (hq : ¬q^2∣z) : StrictDeletions p q z := by
  obtain ⟨ha,he,he'⟩ := h.step_resets hz hb ho hf
  have hs := oneSided_swap ho
  have hf' := (h.symm.crossing (by omega)).reset he' he hb
  have h₁ : ¬p∣z := fun hd=>h.shared_failure hm hc hd hz hb ho ht hp hq hf
  have h₂ : ¬q∣z := fun hd=>h.symm.shared_failure hm.symm hc hd hz hb hs ht hq hp hf'
  refine ⟨h₁,h₂,fun hu=>h.favored_failure hm hc hu hz hb ho ht hp hq hf,
    fun hu=>h.symm.favored_failure hm.symm hc hu hz hb hs ht hq hp hf',?_⟩
  rintro r s x hr ht' hi hx rfl
  have k := h.face_case hr ht' hi hx ht ha he he'
  have k' := h.symm.face_case hr ht' hi hx ht ha he' he
  refine ⟨h.apart_strict hm hr ht' (by omega) hx hz hb ho hf ht h₁ h₂,
    h.symm.apart_strict hm.symm hr ht' (by omega) hx hz hb hs hf' ht h₂ h₁,
    ?_,?_,hm.mixed h k ht hz hb ho hf h₁ h₂ he,hm.symm.mixed h.symm k' ht hz hb hs hf' h₂ h₁ he'⟩
  all_goals rw [Nat.mul_left_comm r s] at h hm hz ho hf hs hf' ht h₁ h₂ ⊢
  · exact h.apart_strict hm ht' hr (by omega) hx hz hb ho hf ht h₁ h₂
  exact h.symm.apart_strict hm.symm ht' hr (by omega) hx hz hb hs hf' ht h₂ h₁

theorem Favored.earlier (hm : Favored p q z) (h : Peak p q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (ho : (test p q z).oneSided (a (z-1)+2))
    (ht : ¬ThreeDistinct z) (hp : ¬p^2∣z) (hq : ¬q^2∣z) (hu : ¬StrictDeletions p q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  wide_failure h hz hc fun hf=>hu
    (hm.strict_deletions h (by omega) (fun he=>hc (prime_iff.mp he)) (by omega) ho hf ht hp hq)

end A211384Rounding
#print axioms A211384Rounding.Favored.mixed
#print axioms A211384Rounding.Favored.strict_deletions
#print axioms A211384Rounding.Favored.earlier
