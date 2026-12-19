import A211384Track22DebtCross

/-!
# Forcing a failed rounding test using only terms below the first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def CoversRequirements (p q z b : Nat) :=
  (∀ r x, IsPrime r → r≠p → r≠q → z=r*x → lossDiv p q x∣b) ∧
  ∀ r s w, IsPrime r → IsPrime s → r≠p → s≠q → r≠s → z=r*(s*w) →
    lossDiv p q (s*w)*lossDiv r p (q*w)*requirement r s (p*(q*w))∣b

theorem two_reset_need (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z)) (hf : a (q*z)=modulus (q*z))
    (hb : CoversRequirements p q z b) : requirement p q z∣b := by
  have hv : 0<p := by have := hp.large;omega
  have hw : 0<q := by have := hq.large;omega
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,ht,hd,hu⟩ := missing_prime (requirement_pos hv hw (by omega : 0<z)) hn
  have hg := Nat.dvd_trans hd (need_flip hp.large hq.large (by omega : 0<z))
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
    exact hu _ (h₃.mul_right h₄) (Nat.dvd_trans (need_delete hp.large hw hr.large (by omega))
      (Nat.mul_dvd_mul_left _ (hb.1 r x hr h₁ h₂ rfl)))
  have hs₀ : ¬s∣r := fun h => hl ((hr.factors _ h).resolve_left (by omega)).symm
  obtain ⟨w,hx'⟩ := (hs.coprime_of_not_dvd hs₀).dvd_of_dvd_mul_left (show s∣r*x from ⟨y,hi⟩)
  subst x
  rw [Nat.mul_left_comm r s] at hi
  have hh' := Nat.mul_left_cancel (by omega : 0<s) hi
  subst y
  exact need_rule hp.large hw hr.large (by omega) (Nat.pos_of_mul_pos_left (by omega : 0<s*w))
    (hb.2 r s w hr hs h₁ h₂ hl rfl) hu h₃ h₄


theorem Peak.need_failure (h : Peak p q z) (hz : 3≤z)
    (hs : share p q z (a (z-1)+2)) (hb : CoversRequirements p q z b) (hi : 0<b)
    (hl : (b-1)*modulus (p*q*z)≤a (p*q*z-1)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  apply (h.crossing hz).one_side hs
  rintro ⟨he,hf⟩
  have hh := need_bigger (by omega) (by omega) (by omega) h.loss
  have hg := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hw := greedy_floor (by omega) hi hl
  have ht := (h.crossing hz).reset he hf (proposal_pos (a:=a) (i:=z) (d:=1) (z:=z))
  obtain ⟨t,ht',hd⟩ := prime_factor h.big
  have hc := (h.origin_pair hz hs ht ht' hd).1
  have := Nat.le_of_dvd hi (two_reset_need h.pair.left h.pair.right h.base hc he hf hb)
  omega

end A211384Rounding
#print axioms A211384Rounding.two_reset_need
#print axioms A211384Rounding.Peak.need_failure
