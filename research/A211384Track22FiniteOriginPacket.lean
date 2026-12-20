import A211384Track22FiniteOriginChain
import A211384Track22FiniteSlotPower

/-!
# Three odd primes within a factor of two when the upper bound on the jump holds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginLimit.square (h : OriginLimit q z d) (hd : d<z)
    (hh : a (z-1)<2*(slots 2 q z+1)) :
    a (z-1)^2<2*multiplier (2*q*z)*Q 2 z := by
  let Y := a (z-1)
  let J := slots 2 q z
  have ht : J*(Y+1)^2 < multiplier (2*q*z)*Q 2 z*a d := h.2
  have hv := term_mono (by omega : d≤z-1)
  have ha : Y≤2*J+1 := by unfold Y J;omega
  change Y^2<_
  rw [Nat.pow_two, Nat.mul_assoc 2]
  have hr : J*(Y+1)<multiplier (2*q*z)*Q 2 z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y+1)
    rw [Nat.mul_assoc J,←Nat.pow_two]
    exact Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (Nat.le_trans hv (Nat.le_add_right _ 1)))
  have hf := Nat.mul_le_mul_right Y ha
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hf
  rw [Nat.mul_add,Nat.mul_one] at hr
  omega

def OriginPacket (z : Nat) := ∃ e, SpanPacket z e ∧ 2<e.card

theorem Peak.origin_packet (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (hd : d<z) (hu : a z≤Q 2 z*a d)
    (hm : 2*multiplier (2*q*z)≤a (Nat.sqrt z)) : OriginPacket z := by
  have ht := h.origin_limit hz hs hf hh hu
  have he := ht.square hd hh
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  obtain ⟨l,hl⟩ := span_project_sheet hz hv
  apply hl.packet hz
  intro hw
  have hb := hw.root hl hz (h.step_resets (by omega) (by omega) hs hf).2.1
  rw [Nat.mul_comm (Q ..)] at hb
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ hm) hb) he

theorem origin_packet_uniform (k b : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → w≤z →
      (test 2 q z).oneSided (a (z-1)+2) → (test 2 q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots 2 q z+1) → 15∣z → 19≤q → multiplier (2*q*z)≤b*z^k →
      OriginPacket z := by
  obtain ⟨w,hw⟩ := slot_root_power b k
  refine ⟨w+27,?_⟩
  rintro q z h hz hs hf hh ⟨t,rfl⟩ hq hm
  have hn := Nat.le_mul_of_pos_left (15*t) (by omega : 0<2*q)
  have ha := hw _ _ h.before (by omega) hn
  exact h.origin_packet (by omega) hs hf hh (by omega : 10*t<15*t)
    (h.origin_fifteen_span hq) (by omega)

end A211384Rounding
#print axioms A211384Rounding.OriginLimit.square
#print axioms A211384Rounding.Peak.origin_packet
#print axioms A211384Rounding.origin_packet_uniform
