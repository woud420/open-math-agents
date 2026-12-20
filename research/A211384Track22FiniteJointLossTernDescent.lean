import A211384Track22FiniteJointLossTernAll
import A211384Track22FiniteSlotMinimum

/-!
# Descent at every odd binary peak with six prime factors including three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_tern_lower (h : SpanSixOdd z) (hz : 0<z) : 6≤z.primeFactors.card := by
  obtain ⟨p,r,s,t,u,v,hp,hr,hs,ht,hu,hv,_,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hm {w : Nat} (hw : Factor z w) : w∈z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hw.prime,hw.dvd,hz.ne'⟩
  let e : Finset Nat := {p,r,s,t,u,v}
  have he : e⊆z.primeFactors := by
    intro w hw
    simp [e] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hm hp
    · exact hm hr
    · exact hm hs
    · exact hm ht
    · exact hm hu
    exact hm hv
  have hc : e.card=6 := by
    unfold e
    repeat rw [Finset.card_insert_of_notMem (by simp;omega)]
    simp
  exact le_trans hc.ge (Finset.card_le_card he)

theorem Peak.joint_tern_seven (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hd : 3∣z) :
    7≤z.primeFactors.card := by
  have h₁ := h.span_double_six (by omega) ho hs hf hh
  have hx := h₁.minimum (by omega)
  have hl := joint_tern_lower h₁ (by omega)
  by_contra! hu
  obtain ⟨x,rfl⟩ := hd
  have := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left (3*x) (by omega : 0<2*q)
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  exact Nat.not_lt_of_ge (h.before.joint_tern_six hn (by omega) ho hm ha (by omega))
    (h.binary_odd_high (by omega) hs hf hh).2

theorem Peak.joint_tern_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ho : ¬2∣z)
    (hd : 3∣z) (hl : z.primeFactors.card≤6) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>by have := h.joint_tern_seven hz hs hf hh ho hd;omega

end A211384Rounding
#print axioms A211384Rounding.joint_tern_lower
#print axioms A211384Rounding.Peak.joint_tern_seven
#print axioms A211384Rounding.Peak.joint_tern_descent
