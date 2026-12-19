import A211384Track22WideOverlap
import A211384Track22FiniteWide

/-!
# Descent when neither multiplier occurs twice in the preferred base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.overlap_earlier (h : Peak p q z) (hc : ¬Nat.Prime z)
    (hu : hasPower (Q p z)) (hv : hasPower (Q q z)) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hm : PreferThree p q z)
    (ht : ¬ThreeDistinct z) (hp : ¬p^2∣z) (hq : ¬q^2∣z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply wide_failure h hz hc
  intro hf
  exact hq ((h.power_overlap (fun hi=>hc (prime_iff.mp hi))
    hu hv (by omega) (by omega) hs hf hm ht).resolve_left hp)

theorem Peak.compare_earlier (h : Peak p q z) (hc : ¬Nat.Prime z)
    (hu : hasPower (Q p z)) (hv : hasPower (Q q z)) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : ∀ r s x, IsPrime r → IsPrime s → r≠s → r≠p → s≠q → 1<x →
      z=r*(s*x) → Q p (s*x)=Q p z → Q q (r*x)=Q q z →
      Q r (s*x)*Q p x<Q p (q*x)*Q r x ∨ a z*a (p*q*x)<a (p*(r*x))*a (q*(s*x))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply wide_failure h hz hc
  intro hf
  obtain ⟨r,s,x,hr,ht,hi,h₁,h₂,hx,he,h₃,h₄,h₅,h₆,_⟩ := h.power_compare
    (fun ha=>hc (prime_iff.mp ha)) hu hv (by omega) (by omega) hs hf
  rcases hh r s x hr ht hi h₁ h₂ hx he h₃ h₄ with hl|hl
  · exact Nat.not_lt_of_ge h₅ hl
  exact Nat.not_lt_of_ge h₆ hl

end A211384Rounding
#print axioms A211384Rounding.Peak.overlap_earlier
#print axioms A211384Rounding.Peak.compare_earlier
