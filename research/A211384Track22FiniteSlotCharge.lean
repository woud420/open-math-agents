import A211384Track22FiniteSlotParity

/-!
# Recovering a large top multiplier below six prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slot_charge (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) : SlotSix z ∨ RootCharge z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  rcases (h.high_slot hz hs hf hh).2.2 with ho|⟨x,j,rfl,hx,hc,_⟩
  · by_cases he : 2∣z
    · rcases h.before.slot_root_even hn (by omega) he ho with he'|he'
      · exact .inl (.inl ⟨he,he'⟩)
      exact .inr he'
    obtain ⟨r,s,t,u,j,fr,fs,ft,fu,fj,hr,hrs,hst,htu,h₁,h₂,h₃,h₄⟩ :=
      h.span_fifth hz hs hf hh ho
    have := fj.prime.large
    have : j≠2 := fun hi=>he (hi ▸ fj.dvd)
    have ha : FiveOdd z := ⟨r,s,t,u,j,fr,fs,ft,fu,fj,hr,hrs,hst,htu,by omega,h₁,h₂,h₃,h₄⟩
    exact (h.before.slot_root_odd hn (by omega) he ha).imp_left Or.inr
  exact .inr (h.before.slot_initial hn (by omega) hc)

theorem Peak.slot_root_cut (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (ho : ¬SlotSix z) :
    a (Nat.sqrt z)<16*multiplier (p*q*z) := by
  have hc := (h.slot_charge hz hs hf hh).resolve_left ho
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hc (h.slot_cube hz hs hf hh))

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_charge
#print axioms A211384Rounding.Peak.slot_root_cut
