import A211384Track22FiniteTieWeightedRounding

/-!
# Polynomially weighted earlier moduli on three prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_weight_triple (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hi : p<q) (hj : q<r) (hy : 0<y) (hc : ThreePrimesOnly p q r y)
    (hd : p*(q*(r*y))≤2*u) (he : 5*(p*(q*(r*y)))≤6*v) (hn : v<n)
    (hu : u<n) (hw : TiePaid n (p*(q*(r*y))) x) :
    Q 2 (15*x)*(6*(p*(q*(r*y)))^2)*modulus (p*(q*(r*y)))≤a u*a v := by
  have hw' := Nat.mul_le_mul_right (r*y) (Nat.mul_le_mul hp.large hq.large)
  rw [Nat.mul_assoc p q] at hw'
  by_cases hv : 400≤q
  · let l := p*(q*(r*y))/3
    have h₃ := hw.2.2
    have h₄ := hw.1.2.1 l v he hn (by unfold l;omega)
    have h₅ := Nat.le_mul_of_pos_right r hy
    have h₆ := Nat.mul_le_mul (by omega : p≤r*y)
      (Nat.mul_le_mul_right (r*y) (by omega : q≤r*y))
    have h₇ := hw.2.1 (r*y) (by omega) (by
      rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc (r*y)]
      exact Nat.le_trans h₆ (Nat.le_mul_of_pos_left _ (by decide)))
    have h₉ := h.tie_weight_wide hp hq hr hy hi hj hc hd
      (by unfold l;omega : p*(q*(r*y))≤3*l+2) (by unfold l;omega) hv hu
    have h₁₀ := Nat.le_trans (Nat.mul_le_mul_left _ h₇) h₉
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left (Q 2 (15*x))
      h₁₀) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₄)))
  have h₁ := Nat.mul_le_mul_right (r*y) (Nat.mul_le_mul (by omega : p≤400) (by omega : q≤400))
  rw [Nat.mul_assoc p q] at h₁
  by_cases hh : p=2 ∧ q=3 ∧ r=5
  · obtain ⟨rfl,rfl,rfl⟩ := hh
    have ha := hw.1.1 _ (by omega : 2*(3*(5*y))≤160000*(3*y)) (by omega)
    have hb := small_mod_three twoPrime threePrime fivePrime hy hc
    have hc' := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<4*y)
      (.inr (by decide)) (by omega)
    have he := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*(3*y)≤2*(4*y)))
        (term_mono (by omega : 2*(5*y)≤3*(4*y))))
      (Nat.le_trans hc' (Nat.mul_le_mul (term_mono (by omega : 2*(3*(4*y))≤v))
        (term_mono (by omega : 4*y≤5*y))))
    rw [Nat.mul_comm (Q .. * _)]
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*y))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))
    rw [Nat.mul_assoc (a (3*(5*y)))] at hb
    rw [Nat.mul_assoc (a _)]
    exact Nat.le_trans hb (Nat.mul_le_mul (term_mono (by omega)) he)
  have ha := hw.1.1 _ (by omega : p*(q*(r*y))≤160000*(r*y)) (by omega)
  rw [Nat.mul_comm (Q .. * _)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  by_cases he : 5≤p
  · have hh' := Nat.mul_le_mul_right (q*(r*y)) he
    exact h.small_mod_high hp hq hr hy hi hj hc (by omega) (by omega) hn he
  have h₂ : p≠4 := by intro hh';subst p;have := hp.factors 2 (by decide);omega
  have := hp.large
  exact h.small_mod_low hp hq hr hy hi hj hc (by omega) (by omega) hn (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_weight_triple
