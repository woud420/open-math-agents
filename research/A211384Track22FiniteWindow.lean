import A211384Track22MixedShape
import A211384Track22FiniteSmall

/-!
# Binary descent outside a window for the two middle prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_window (b c : Nat) :
    ∃ k, ∀ l, ∃ w, ∀ n p q r s x, OddBand n b (p*(q*(r*(s*x)))) →
      IsPrime p → IsPrime q → IsPrime r → IsPrime s → p<q → q<r → r<s →
      FourSupport p q r s x → a (p*(q*(r*(s*x))))≤c*modulus (p*(q*(r*(s*x)))) →
      x≤l → w≤p*(q*(r*(s*x))) → MidWindow k l p q r s := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.mixed_shape b c
  refine ⟨0,fun l => ⟨u,?_⟩⟩
  intro n p q r s x h hp hq hr hs h₁ h₂ h₃ hf hm hx hw
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_window_descent (b : Nat) :
    ∃ k, ∀ l, ∃ w, ∀ t z p q r s x, Peak 2 t z → ¬2∣z → Q 2 z≤b →
      z=p*(q*(r*(s*x))) → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      p<q → q<r → r<s → FourSupport p q r s x → x≤l → w≤z →
      ¬MidWindow k l p q r s → share 2 t z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 t z).fits (proposal a z d z)) ∧
        a z=a (z-1)+1 ∧ Earlier (2*t*z) := by
  obtain ⟨k,hk⟩ := finite_window b 1
  refine ⟨k,?_⟩
  intro l
  obtain ⟨w,hw⟩ := hk l
  refine ⟨w+26,?_⟩
  intro t z p q r s x h ho hb he hp hq hr hs h₁ h₂ h₃ hf hx hz hd hsh
  have h₄ := h.base
  have ht := h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index ht (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hn
  have hy : OddBand (2*t*z) b z := ⟨h.before,⟨h₄,hn,hb⟩,ho⟩
  have hc : ¬Nat.Prime z := by
    intro hpr
    have hpz : p∣z := he.symm ▸ Nat.dvd_mul_right ..
    have hqz : q∣z := by rw [he];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _
    have := hp.large
    rcases (Nat.dvd_prime hpr).mp hpz with hh|hh <;>
      rcases (Nat.dvd_prime hpr).mp hqz with hu|hu <;> omega
  have hu := h.crossing (by omega)
  obtain ⟨hall,hunit⟩ := hu.one_side hsh (by
    intro hh
    have hm := (hu.triple_reset hsh (hu.reset hh.1 hh.2 proposal_pos)).2.1
    apply hd
    subst z
    exact hw _ _ _ _ _ _ hy hp hq hr hs h₁ h₂ h₃ hf (by rw [Nat.one_mul]; omega) hx (by omega))
  exact ⟨hall,hunit,composite_from_failure h (by omega : 26≤z)
    (Nat.le_refl _) hc (one_dvd _) (hall _ (by decide))⟩

end A211384Rounding
#print axioms A211384Rounding.finite_window
#print axioms A211384Rounding.finite_window_descent
