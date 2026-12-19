import A211384Track22WideSupport

/-!
# A square of one of the two multipliers must divide the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.power_overlap (h : Peak p q z) (hc : ¬IsPrime z)
    (hu : hasPower (Q p z)) (hv : hasPower (Q q z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) (hm : PreferThree p q z)
    (ht : ¬ThreeDistinct z) : p^2∣z ∨ q^2∣z := by
  obtain ⟨r,s,x,hr,hs',hi,hrp,hsq,hx,he,h₁,h₂,_⟩ := h.two_attain hc hu hv hz hb hs hf
  have ha := (h.step_resets hz hb hs hf).1
  have hn : p≠q := by
    rintro rfl
    exact h.repeated hc hu (h.step_resets hz hb hs hf).2.1
  subst z
  have hh := (wide_support h hr hs' hx hi (by omega) (by omega) h₁ h₂ ha ht).2.2.2
  have hd := small_support h.pair.left h.pair.right hn (fun hy=>ht
    (hm _ _ _ hh (by ac_rfl) hy))
  have hv' (d : Nat) (hp : IsPrime d) (h₃ : d∣x) : d^2∣r*(s*x) := by
    have h₄ : d=r ∨ d=s := by
      by_cases h₅ : d=r
      · exact .inl h₅
      exact .inr (Classical.byContradiction fun h₆=> ht
        ⟨r,s,d,hr,hs',hp,hi,Ne.symm h₅,Ne.symm h₆,Nat.dvd_mul_right ..,
          Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..),
          Nat.dvd_trans h₃ (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))⟩)
    rw [Nat.pow_two]
    rcases h₄ with rfl|rfl
    · exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans h₃ (Nat.dvd_mul_left ..))
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ h₃) (Nat.dvd_mul_left ..)
  exact (hd x hx (Nat.dvd_refl _)).imp (hv' _ h.pair.left) (hv' _ h.pair.right)

end A211384Rounding
#print axioms A211384Rounding.Peak.power_overlap
