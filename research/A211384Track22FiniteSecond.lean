import A211384Track22WideTiny
import A211384Track22FiniteOverlap

/-!
# A failed test at one of two peaks using one prime power quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ExchangeBound (p q z : Nat) :=
  ∀ r x, IsPrime r → r≠p → z=r*x → 1<x → ¬IsPrime x → Peak p r (q*x) →
    a (q*x)≠modulus (q*x) → (test p r (q*x)).oneSided (a (q*x-1)+2)

theorem Peak.second_earlier (h : Peak p q z) (hc : ¬Nat.Prime z)
    (hu : hasPower (Q p z)) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hm : PreferThree p q z)
    (ht : ¬ThreeDistinct z) (hp : ¬p^2∣z) (hq : ¬q^2∣z)
    (hd : ExchangeBound p q z) :
    Earlier (p*q*z) ∧ (FailedComposite p q z ∨
      ∃ r x, z=r*x ∧ Peak p r (q*x) ∧ FailedComposite p r (q*x)) := by
  by_cases hf : (test p q z).fits (a (z-1)+2)
  · obtain ⟨r,x,hr,hi,he,hx,hy,hh,hn⟩ := h.second_exit (fun hl=>hc (prime_iff.mp hl))
      hu (by omega) (by omega) hs hf hm ht hp hq
    have hv := hd r x hr hi he hx hy hh hn
    have hl := second_no_fit hh h.pair.right hx hy hn (by omega) hv
    have hq' := h.pair.right.large
    have hw := lt_index hq' (by omega : 0<x)
    have ha : a (q*x)=a (q*x-1)+1 :=
      ((hh.crossing (by omega)).witness hh.base (Nat.le_refl _) (Nat.one_dvd _)
        (by rwa [show proposal a (q*x) 1 (q*x)=a (q*x-1)+2 by unfold proposal next;omega])).2.1
    have hc' : ¬Nat.Prime (q*x) := by
      intro hi'
      rcases (prime_iff.mpr hi').factors x (Nat.dvd_mul_left ..) with h₁|h₁ <;> omega
    obtain ⟨h₁,h₂⟩ := wide_failure hh (second_tiny h.pair.right hx hy ha) hc' hl
    exact ⟨by rwa [show p*q*z=p*r*(q*x) by rw [he];ac_rfl],.inr ⟨r,x,he,hh,h₁⟩⟩
  obtain ⟨h₁,h₂⟩ := wide_failure h hz hc hf
  exact ⟨h₂,.inl h₁⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.second_earlier
