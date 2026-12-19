import A211384Track22SourcePair

/-!
# Reducing the inherited factor to prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem debt_mono (hi : 0<i) (hj : 0<j) (hu : 0<u) (hv : 0<v)
    (h₁ : i∣u) (h₂ : j∣v) : pairDebt p q z i j∣pairDebt p q z u v := by
  apply (residual_spec (Nat.mul_pos (positive hi) (positive hj))).mpr
  exact Nat.dvd_trans (Nat.mul_dvd_mul (divides h₁) (divides h₂))
    ((residual_spec (Nat.mul_pos (positive hu) (positive hv))).mp (Nat.dvd_refl _))

theorem debt_base (hi : 0<i) (hj : 0<j)
    (hd : i∣z) (he : j∣q*z) (hp : 1<p) (hq : 0<q) (hz : 0<z) :
    pairDebt p q z i j∣b := by
  apply (residual_spec (Nat.mul_pos (positive hi) (positive hj))).mpr
  rw [Nat.mul_assoc p q z]
  exact Nat.dvd_trans (Nat.mul_dvd_mul (divides hd)
    (Nat.dvd_trans (divides he) (in_modulus hp (Nat.mul_pos hq hz)))) (Nat.dvd_mul_left ..)

theorem debt_swap (p q z i j : Nat) : pairDebt p q z i j=pairDebt q p z j i := by
  rw [pairDebt,pairDebt,Nat.mul_comm p q,Nat.mul_comm (a i)]

theorem side_delete (hp : IsPrime p) (hi : i<p*z) (hd : i∣p*z) (hn : ¬i∣z) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ i∣p*x := by
  obtain ⟨r,y,hr,he,hv⟩ := prime_deletion hi hd
  have hp' := hp.large
  have hr' := hr.large
  have ht : r≠p := by
    intro ht
    subst r
    exact hn (by rw [Nat.mul_left_cancel (by omega : 0<p) he];exact hv)
  obtain ⟨x,hx⟩ := (hr.coprime_of_not_dvd (fun h => ht
    ((hp.factors _ h).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show r∣p*z from ⟨y,he⟩)
  rw [hx,Nat.mul_left_comm] at he
  exact ⟨r,x,hr,ht,hx,by rw [Nat.mul_left_cancel (by omega : 0<r) he];exact hv⟩

def CoversPairs (p q z b : Nat) :=
  ∀ r s x y, IsPrime r → IsPrime s → r≠p → s≠q → z=r*x → z=s*y →
    pairDebt p q z (p*x) (q*y)∣b

theorem inherited_iff (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) :
    inherited p q z∣b ↔ CoversPairs p q z b := by
  have h₁ := hp.large
  have h₂ := hq.large
  have hp' : 0<p := by omega
  have hq' : 0<q := by omega
  rw [inherited_pairs h₁ h₂ hz]
  constructor
  · intro hh r s x y hr hs _ _ he hf
    have hx := Nat.pos_of_mul_pos_left (he ▸ hz : 0<r*x)
    have hy := Nat.pos_of_mul_pos_left (hf ▸ hz : 0<s*y)
    exact hh _ _ (Nat.mul_pos hp' hx)
      (Nat.mul_lt_mul_of_pos_left (by rw [he];exact lt_index hr.large hx) hp')
      (Nat.mul_dvd_mul_left _ (by rw [he];exact Nat.dvd_mul_left ..))
      (Nat.mul_pos hq' hy)
      (Nat.mul_lt_mul_of_pos_left (by rw [hf];exact lt_index hs.large hy) hq')
      (Nat.mul_dvd_mul_left _ (by rw [hf];exact Nat.dvd_mul_left ..))
  intro hh i j hi hil hid hj hjl hjd
  by_cases hl : i∣z
  · exact debt_base hi hj hl hjd h₁ hq' hz
  by_cases hm : j∣z
  · rw [debt_swap]
    exact debt_base hj hi hm hid h₂ hp' hz
  obtain ⟨r,x,hr,hrp,he,ha⟩ := side_delete hp hil hid hl
  obtain ⟨s,y,hs,hsq,hf,hb⟩ := side_delete hq hjl hjd hm
  have hx := Nat.pos_of_mul_pos_left (he ▸ hz : 0<r*x)
  have hy := Nat.pos_of_mul_pos_left (hf ▸ hz : 0<s*y)
  exact Nat.dvd_trans (debt_mono hi hj (Nat.mul_pos hp' hx) (Nat.mul_pos hq' hy) ha hb)
    (hh r s x y hr hs hrp hsq he hf)

end A211384Rounding
#print axioms A211384Rounding.debt_mono
#print axioms A211384Rounding.debt_base
#print axioms A211384Rounding.debt_swap
#print axioms A211384Rounding.side_delete
#print axioms A211384Rounding.inherited_iff
