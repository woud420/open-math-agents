import A211384Track22FiniteSlotFive

/-!
# Six distinct prime factors for any pair with small top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def SlotSix (z : Nat) := (2∣z ∧ FiveOdd z) ∨ SpanSixOdd z

theorem Peak.slot_six (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : 2*multiplier (p*q*z)≤z) : SlotSix z := by
  have h₁ := h.slot_five hz hs hf hh hm
  by_cases he : 2∣z
  · exact .inl ⟨he,h₁⟩
  right
  obtain ⟨r,s,t,u,v,fr,fs,ft,fu,fv,hr,hrs,hst,htu,huv⟩ := h₁.ordered
  obtain ⟨x,hx⟩ := fr.corner_five fs ft fu fv hrs hst htu huv
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (by omega : 0<r*(s*(t*(u*(v*x)))))))))
  by_cases hc : SpanFive r s t u v x
  · have hp := h.pair.left.large
    have hq := h.pair.right.large
    have hl := h.before.slot_five_odd fr.prime fs.prime ft.prime fu.prime hr hrs hst htu huv
      hx' hc hx (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
    have := h.slot_multiplier hz hs hf hh hl
    omega
  unfold SpanFive at hc
  push Not at hc
  obtain ⟨j,hj,hj',hd,h₂,h₃,h₄,h₅⟩ := hc
  have fj : Factor z j := ⟨hj,by rw [hx];exact Nat.dvd_mul_left_of_dvd hd _⟩
  have := hj.large
  have : j≠2 := fun hi=>he (hi ▸ fj.dvd)
  exact span_six_insert fr fs ft fu fv fj hr hrs hst htu huv (by omega) hj' h₂ h₃ h₄ h₅

theorem Peak.slot_six_descent (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : 2*multiplier (p*q*z)≤z) (ho : ¬SlotSix z) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent hz hc fun hf=>ho (h.slot_six hz hs hf hh hm)

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_six
#print axioms A211384Rounding.Peak.slot_six_descent
