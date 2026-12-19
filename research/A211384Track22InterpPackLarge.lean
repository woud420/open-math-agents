import A211384Track22InterpPackWidths
import A211384Track22HalvingReserve

/-!
# A fourfold jump from a gap in the doubled row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.pack_first (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hd : 2*Q 2 (z-1)≤interior 2 z) :
    2*K 2 z≤(test 2 q z).first (a (z-1)+2) := by
  apply Nat.le_of_not_lt
  intro ht
  have hl := (h.crossing (by omega)).pack_width hs hf ht
  have hu : Q 2 z≤Q 2 (z-1) := by
    have := (h.strict_or_half hz (by omega) hs hf).1
    omega
  have hh := Nat.mul_le_mul_right (a (z-1)+2) hu
  rw [Nat.mul_add (Q 2 (z-1)),quot,Nat.mul_comm _ 2] at hh
  unfold interior at hd
  have := term_mono (prev_index (by decide : 1<2) (by omega : 1<z))
  omega

theorem Peak.pack_large (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hd : 2*Q 2 (z-1)<interior 2 z ∨
      (2*Q 2 (z-1)≤interior 2 z ∧ a (2*q)≤Q 2 (z-1)*(interior q z+1))) :
    BothLarge 2 q z ∧ 4*(a (z-1)+2)<a z := by
  have hc := h.crossing (by omega)
  have hh : BothLarge 2 q z := by
    refine ⟨h.pack_first hz hs hf (by omega),?_⟩
    apply Nat.le_of_not_lt
    intro ht
    obtain ⟨h₁,h₂⟩ := h.pack_short_right hz hs hf ht
    omega
  exact ⟨hh,Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hc.slots_ge) (hc.both_reserve hs hf hh))⟩

theorem Peak.pack_narrow (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hj : a z≤4*(a (z-1)+2)) :
    interior 2 z≤2*Q 2 (z-1) ∧
    (2*Q 2 (z-1)≤interior 2 z →
      23<q ∧ Q 2 (z-1)<Q 2 q*Q 2 (q/2) ∧ Q 2 (z-1)*(interior q z+1)<a (2*q)) := by
  have hh := fun hd=>Nat.not_le_of_lt (h.pack_large hz hs hf hd).2 hj
  refine ⟨Nat.le_of_not_lt fun hi=>hh (.inl hi),?_⟩
  intro hd
  have ht := Nat.lt_of_not_ge fun hv=>hh (.inr ⟨hd,hv⟩)
  have ho := h.pair.odd
  have hp := h.pair.right.large
  have hq : 3≤q := by omega
  have hv := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) ht
  refine ⟨?_,pack_product (by omega) hq h.pair.right hv,ht⟩
  apply Nat.lt_of_not_ge
  intro hi
  have hu := (h.pack_base hz (by omega) hs hf).2
  have := h.pack_small_strict hz (by omega) hs hf hi
  have he := odd_prime_not_even h.pair.right hq
  exact Nat.not_le_of_lt hv (Nat.le_trans (pack_outer hq he (by omega))
    (Nat.mul_le_mul (by omega) (interior_half (by omega) hq he)))

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_first
#print axioms A211384Rounding.Peak.pack_large
#print axioms A211384Rounding.Peak.pack_narrow
