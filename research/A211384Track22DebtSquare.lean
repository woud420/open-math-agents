import A211384Track22DebtStep

/-!
# An earlier bound on the multiplier for a repeated prime at a greedy reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem requirement_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<requirement p q z :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.mul_pos (positive (Nat.mul_pos hp hz)) (positive (Nat.mul_pos hq hz)))

def SquareCap (p z b : Nat) :=
  ∀ r x, IsPrime r → r≠p → z=r*x → lossDiv p p x∣b

theorem need_square (hp : IsPrime p) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z)) (hb : SquareCap p z b) : requirement p p z∣b := by
  have hv := hp.large
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,ht,hd,hu⟩ := missing_prime (requirement_pos (by omega : 0<p)
    (by omega : 0<p) (by omega : 0<z)) hn
  have hg := Nat.dvd_trans hd (need_flip hv hv (by omega : 0<z))
  obtain ⟨r,x,hr,h₁,hh,hx,hs⟩ :=
    escape_clean hp hz hc he ht (Nat.dvd_trans hg (Nat.gcd_dvd_left ..))
  subst z
  exact hu _ (hs.mul_right hs) (Nat.dvd_trans (need_delete hv (by omega)
    hr.large (by omega)) (Nat.mul_dvd_mul_left _ (hb r x hr h₁ rfl)))

theorem greedy_floor (hn : 3≤n) (hb : 0<b)
    (hh : (b-1)*modulus n≤a (n-1)) : b≤multiplier n := by
  have hm := (Nat.le_div_iff_mul_le (modulus_pos n)).mpr hh
  have he := recurrence hn
  have hv := Nat.eq_of_mul_eq_mul_right (modulus_pos n)
    ((multiplier_eq (by omega : 0<n)).trans he)
  omega

theorem Peak.square_failure (h : Peak p p z) (hz : 3≤z)
    (hs : share p p z (a (z-1)+2)) (hb : SquareCap p z b) (hi : 0<b)
    (hl : (b-1)*modulus (p*p*z)≤a (p*p*z-1)) :
    (∀ d, 0<d → ¬(test p p z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hp := h.pair.left
  have hv := hp.large
  apply (h.crossing hz).one_side hs
  rintro ⟨he,_⟩
  have hh := need_bigger (by omega) (by omega) (by omega) h.loss
  have hg := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<p))
  have hw := greedy_floor (by omega) hi hl
  by_cases hc : IsPrime z
  · have := prime_step hc hz
    have hf := (h.crossing hz).reset he he (proposal_pos (a:=a) (i:=z) (d:=1) (z:=z))
    have := (h.crossing hz).triple_reset hs hf
    have := positive (by omega : 0<z-1)
    omega
  have := Nat.le_of_dvd hi (need_square hp h.base hc he hb)
  omega

end A211384Rounding
#print axioms A211384Rounding.requirement_pos
#print axioms A211384Rounding.need_square
#print axioms A211384Rounding.greedy_floor
#print axioms A211384Rounding.Peak.square_failure
