import A211384Track22RecoverScaleSurge

/-!
# Two successive doublings dominate every fixed linear factor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem scale_fourfold (c : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n z x y, FirstTie n z x y → 4*t < n →
      c*t*a t < a (4*t) := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (scale_double (c^5))
  filter_upwards [eventually_ge_atTop (s+1)] with t ht
  intro n z x y h hn
  have h₁ := hs t (by omega) n z x y h (by omega)
  have h₂ := hs (2*t) (by omega) n z x y h (by omega)
  have hv : c*t < Q 2 (2*t)*Q 2 t := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [Nat.mul_pow,Nat.mul_pow]
    have he : c^5*t^5 ≤ c^5*(2*t)^3*(c^5*t^3) := by
      by_cases hc : c=0
      · simp [hc]
      have hh : c^5*(2*t)^3 ≥ t^2 := (Nat.pow_le_pow_right (by omega : 0<t)
        (by decide : 2≤3)).trans ((Nat.pow_le_pow_left (by omega : t≤2*t) _).trans
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<c))))
      exact (by ring : c^5*t^5=t^2*(c^5*t^3)).le.trans (Nat.mul_le_mul_right _ hh)
    exact he.trans_lt (Nat.mul_lt_mul_of_lt_of_lt h₂ h₁)
  have hh := Nat.mul_lt_mul_of_pos_right hv (positive (by omega : 0 < t))
  rwa [Nat.mul_assoc (Q 2 (2*t)),quot,quot,show 2*(2*t)=4*t by omega] at hh

theorem scale_split (c : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ n z x y, FirstTie n z x y → i < n →
      ∀ r s, 4 ≤ r → r ≤ s → i = r*s → c*i*(a r*a s) < a i := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp (scale_fourfold (c*12*a 12))
  filter_upwards [eventually_ge_atTop (12*(w+1))] with i hi
  intro n z x y h hn r s hr hs he
  have aux (j d) (hj : 4*j ≤ i) (hh : i ≤ 12*j) (hd : d ≤ 12)
      (ha : a r*a s ≤ a d*a j) : c*i*(a r*a s) < a i := by
    have hp := hw j (by omega) n z x y h (by omega)
    calc
      _ ≤ c*(12*j)*(a 12*a j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hh)
        (ha.trans (Nat.mul_le_mul_right _ (term_mono hd)))
      _ = c*12*a 12*j*a j := by ring
      _ < a (4*j) := hp
      _ ≤ _ := term_mono hj
  by_cases hb : 12 ≤ r
  · exact aux (i/4) 4 (by omega) (by omega) (by decide)
      ((h.rough_split hn he hb (hb.trans hs) (by decide)).trans_eq (Nat.mul_comm ..))
  exact aux s r ((Nat.mul_le_mul_right s hr).trans_eq he.symm)
    (he.le.trans (Nat.mul_le_mul_right s (by omega : r ≤ 12))) (by omega) le_rfl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_fourfold
#print axioms A211384Rounding.LastFall.scale_split
