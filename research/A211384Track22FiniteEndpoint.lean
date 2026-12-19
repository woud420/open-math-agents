import A211384Track22FiniteGrowth

/-!
# Explicit cutoffs on a binary peak obtained from a large doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def binaryBox (b : Nat) := 800*recordBox (b^23*b^23)

theorem Prior.box_witness (h : Prior n) (hn : 2*x≤n)
    (hx : binaryBox b≤x) : ∃ d, 1<d ∧ 400*d≤x ∧ b^23<Q 2 d := by
  have hv := recordBox_ge (b^23*b^23)
  unfold binaryBox at hx
  obtain ⟨d,hd,hh,hg⟩ := h.offset_double_record (r:=b^23) (by omega)
  exact ⟨d,hd,by omega,hg⟩

theorem Peak.box_binary (h : Peak 2 q z) (hb : binaryBox (Q 2 z)≤q) :
    JointSparse z ∧ (¬2∣q*z → (3∣q*z ∨ 5∣q*z) →
      Q 2 z*modulus (q*z)<a (q*z) ∧ Q 2 (q*z-1)≤Q 2 (q*z)) := by
  have hz := h.base
  have hn := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  obtain ⟨d,hd,hh,hg⟩ := h.before.box_witness hn hb
  have hi := q_pos (by decide : 0<2) (by omega : 0<z)
  have ht := Nat.pow_le_pow_right hi (by decide : 2≤23)
  rw [Nat.pow_two] at ht
  refine ⟨h.joint_ceiling hd (Nat.lt_of_le_of_lt ht hg) (by omega),?_⟩
  intro ho hx
  refine ⟨?_,h.tail_every_previous ho hx hd hg h.pair.right (Nat.dvd_mul_right ..) hh⟩
  exact Nat.lt_of_not_ge fun he => Nat.not_lt_of_ge hh
    (h.tail_every ho hx hd hg he h.pair.right (Nat.dvd_mul_right ..))

theorem Peak.box_share (h : Peak 2 q z) (hb : binaryBox (Q 2 z)≤q)
    (ho : ¬2∣z) (hd : 3∣z ∨ 5∣z) (hs : share 2 q z (a (z-1)+2)) :
    (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hz := h.base
  have hq := h.pair.odd.resolve_left (by decide)
  have hv := offset_not_even (odd_prime_not_even h.pair.right
    (by have := h.pair.right.large;omega)) ho
  apply (h.crossing (by omega)).one_side hs
  rintro ⟨_,he⟩
  have ha := ((h.box_binary hb).2 hv (hd.imp (fun hv => Nat.dvd_mul_left_of_dvd hv _)
    (fun hv => Nat.dvd_mul_left_of_dvd hv _))).1
  rw [he] at ha
  exact Nat.not_le_of_lt ha (Nat.le_mul_of_pos_left _ (q_pos (by decide) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.box_witness
#print axioms A211384Rounding.Peak.box_binary
#print axioms A211384Rounding.Peak.box_share
