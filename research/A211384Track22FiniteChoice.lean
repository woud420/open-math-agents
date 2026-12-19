import A211384Track22FiniteEndpoint
import A211384Track22Bridge
import A211384Track22OffsetLUniversal

/-!
# A finite reduction for the first decrease at any fixed base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Earlier (n : ℕ) :=
  ∃ i, i<n ∧ 1 < i ∧ ¬Nat.Prime i ∧ i≠10 ∧ i≠25 ∧
    OMA.S_oeis_a211384.a i=OMA.S_oeis_a211384.a (i-1)+1

def baseBox (z : ℕ) := max (oddBox z) (binaryBox (Q 2 z))

theorem Peak.outside_box (h : Peak p q z) (hl : p≤q) (hb : baseBox z≤q) :
    p=2 ∧ JointSparse z ∧
      (¬2∣z → (3∣z ∨ 5∣z) → 26≤z → ¬Nat.Prime z →
       share p q z (a (z-1)+2) → Earlier (p*q*z)) := by
  have hz := h.base
  obtain ⟨hu,hv⟩ := max_le_iff.mp hb
  have hp := h.offset_binary hl (hu.trans (Nat.le_mul_of_pos_right _ (by omega)))
  subst p
  refine ⟨rfl,(h.box_binary hv).1,?_⟩
  intro ho hd hi hc hs
  exact composite_from_failure h hi (Nat.le_refl _) hc (one_dvd _)
    ((h.box_share hv ho hd hs).1 1 (by decide))

theorem finite_choice (hd : ¬Prior n) (he : ¬Earlier n) :
    ∃ p q z, Peak p q z ∧ p≤q ∧ p*q*z<n ∧ p < max (6*z) 10000000000 ^ 2100006 ∧
      (q<baseBox z ∨ (p=2 ∧ JointSparse z ∧
        (¬2∣z → (3∣z ∨ 5∣z) → 26≤z → ¬Nat.Prime z → ¬share p q z (a (z-1)+2)))) := by
  obtain ⟨p,q,z,h,hi⟩ := peak_exists hd
  have hh : ∃ p q z, Peak p q z ∧ p≤q ∧ p*q*z<n := by
    rcases Nat.le_total p q with hl|hl
    · exact ⟨p,q,z,h,hl,hi⟩
    exact ⟨q,p,z,h.symm,hl,by rw [Nat.mul_comm q];exact hi⟩
  obtain ⟨u,v,x,hu,hv,hx⟩ := hh
  refine ⟨u,v,x,hu,hv,hx,hu.offset_all_bases hv,?_⟩
  rcases Nat.lt_or_ge v (baseBox x) with ht|ht
  · exact .inl ht
  obtain ⟨hp,hw,hn⟩ := hu.outside_box hv ht
  refine .inr ⟨hp,hw,?_⟩
  intro ho hd hi hc hs
  obtain ⟨i,hl,hi'⟩ := hn ho hd hi hc hs
  exact he ⟨i,hl.trans hx,hi'⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.outside_box
#print axioms A211384Rounding.finite_choice
