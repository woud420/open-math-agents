import A211384Track22FaceSupport
import A211384Track22FiniteLevel

/-!
# An earlier composite unit from earlier quotient increases at a two-prime base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Peak.face_failure (h : Peak p q (r*(s*x))) (hr : Nat.Prime r) (ht : Nat.Prime s)
    (hi : r<s) (hx : 1<x) (hz : 26≤r*(s*x)) (hc : ¬ThreeDistinct (r*(s*x)))
    (hs : (test p q (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hn : ¬FaceCase p q r s x) :
    FailedComposite p q (r*(s*x)) ∧ Earlier (p*q*(r*(s*x))) := by
  have hh : ¬Nat.Prime (r*(s*x)) := by
    have hl := hr.one_lt
    have hu := lt_index ht.one_lt (by omega : 0<x)
    have hv := lt_index hl (by omega : 0<s*x)
    intro he
    rcases (prime_iff.mpr he).factors (s*x) (Nat.dvd_mul_left ..) with h₁|h₁ <;> omega
  have hf : ¬(test p q (r*(s*x))).fits (proposal a (r*(s*x)) 1 (r*(s*x))) := by
    rw [show proposal a (r*(s*x)) 1 (r*(s*x))=a (r*(s*x)-1)+2 by unfold proposal next;omega]
    intro he
    obtain ⟨ha,hb,hd⟩ := h.step_resets (by omega) (by omega) hs he
    exact hn (h.face_case (prime_iff.mpr hr) (prime_iff.mpr ht) hi hx hc ha hb hd)
  exact ⟨⟨_,1,hz,Nat.le_refl _,hh,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hh (one_dvd _) hf⟩

theorem Peak.face_growth_failure (h : Peak p q (r*(s*x))) (hr : Nat.Prime r) (ht : Nat.Prime s)
    (hi : r<s) (hx : 1<x) (hz : 26≤r*(s*x)) (hc : ¬ThreeDistinct (r*(s*x)))
    (hs : (test p q (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hn : ¬Concentrated p q r s x) :
    FailedComposite p q (r*(s*x)) ∧ Earlier (p*q*(r*(s*x))) :=
  h.face_failure hr ht hi hx hz hc hs (fun k=>hn k.bound)

theorem Peak.face_flat_failure (h : Peak p q (r*(s*x))) (hr : Nat.Prime r) (ht : Nat.Prime s)
    (hi : r<s) (hx : 1<x) (hz : 26≤r*(s*x)) (hc : ¬ThreeDistinct (r*(s*x)))
    (hs : (test p q (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hh : PreferThree p q (r*(s*x))) (he : Q p (q*x)=Q p x)
    (hn : p=q ∨ ¬cover p q x) :
    FailedComposite p q (r*(s*x)) ∧ Earlier (p*q*(r*(s*x))) := by
  apply h.face_failure hr ht hi hx hz hc hs
  intro k
  have ha := k.pair_cover h hh hc (by rw [value,←he,quot,Nat.mul_assoc])
  exact hn.elim ha.1 (fun hw=>hw ha.2)

end A211384Rounding
#print axioms A211384Rounding.Peak.face_failure
#print axioms A211384Rounding.Peak.face_growth_failure
#print axioms A211384Rounding.Peak.face_flat_failure
