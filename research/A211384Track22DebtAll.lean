import A211384Track22DebtBoth

/-!
# All denominator primes at two resets with no first occurrence hypothesis
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def CoversShares (p q z b : Nat) :=
  (∀ r x, IsPrime r → r≠p → r≠q → z=r*x → lossDiv p q x∣b) ∧
  ∀ r s w, IsPrime r → IsPrime s → r≠p → s≠q → r≠s → z=r*(s*w) →
    lossDiv p q (s*w)*lossDiv r p (q*w)*lossDiv r s (p*(q*w))∣b

theorem two_reset_denominator (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z)) (hf : a (q*z)=modulus (q*z))
    (hb : CoversShares p q z b) : lossDiv p q z∣b := by
  have hv : 0<p := by have := hp.large;omega
  have hw : 0<q := by have := hq.large;omega
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,ht,hd,hu⟩ := missing_prime (loss_pos hv (by omega : 0<z)) hn
  have hg := Nat.dvd_trans hd (loss_common hv (by omega : 0<z))
  obtain ⟨r,x,hr,h₁,hh,hx,h₃⟩ :=
    escape_clean hp hz hc he ht (Nat.dvd_trans hg (Nat.gcd_dvd_left ..))
  obtain ⟨s,y,hs,h₂,hi,hy,h₄⟩ :=
    escape_clean hq hz hc hf ht (Nat.dvd_trans hg (Nat.gcd_dvd_right ..))
  have hr' := hr.large
  have hs' := hs.large
  subst z
  by_cases hl : r=s
  · subst s
    have := Nat.mul_left_cancel (by omega : 0<r) hi
    subst y
    exact hu _ (h₃.mul_right h₄) (Nat.dvd_trans (loss_delete hv hw (by omega) (by omega))
      (Nat.mul_dvd_mul_left _ (hb.1 r x hr h₁ h₂ rfl)))
  have hs₀ : ¬s∣r := fun h => hl ((hr.factors _ h).resolve_left (by omega)).symm
  obtain ⟨w,hx'⟩ := (hs.coprime_of_not_dvd hs₀).dvd_of_dvd_mul_left (show s∣r*x from ⟨y,hi⟩)
  subst x
  rw [Nat.mul_left_comm r s] at hi
  have hh' := Nat.mul_left_cancel (by omega : 0<s) hi
  subst y
  exact denominator_rule hv hw (by omega) (by omega) (Nat.pos_of_mul_pos_left (by omega : 0<s*w))
    (hb.2 r s w hr hs h₁ h₂ hl rfl) hu h₃ h₄

end A211384Rounding
#print axioms A211384Rounding.two_reset_denominator
