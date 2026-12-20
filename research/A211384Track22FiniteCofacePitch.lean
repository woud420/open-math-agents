import A211384Track22CofaceAsk
import A211384Track22FiniteCornerNumExact

/-!
# The top pitch from F and the earlier quotient on each prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_pitch_exact (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    K q (p*z)=(primeRows z).lcm (cofaceAsk p q z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hp' hz'))
    rw [pitch hq.large (Nat.mul_pos hp' hz'),←Nat.mul_assoc,Nat.mul_comm q p]
    suffices h : RungCover z (p*q) ((primeRows z).lcm (cofaceAsk p q z)*a (p*z)) from
      h.pair hp hq he ha hb
    intro r w hr hw
    have hw' := Nat.pos_of_mul_pos_left (show 0<r*w by omega)
    have hi : CornerIndex z w :=
      ⟨hw',by rw [hw];exact lt_index hr.large hw',by rw [hw];exact Nat.dvd_mul_left ..⟩
    exact (coface_ask_spec hp' hq' hz' hw' hi.2.2).mp
      (Finset.dvd_lcm ((prime_rows_iff hz').mpr (prime_cut_of_eq hr hw hi)))
  apply Finset.lcm_dvd
  intro w hw
  have hi := ((prime_rows_iff hz').mp hw).1
  exact coface_ask_dvd hp' hq.large hz' hi.1 hi.2.1 hi.2.2

theorem coface_ask_lower (hp : 0<p) (hq : 1<q) (hz : 0<z)
    (hi : 0< i) (hl : i<z) (hd : i∣z) :
    cofaceAsk p q z i≤K q (p*z) :=
  Nat.le_of_dvd (pitch_pos hq (Nat.mul_pos hp hz)) (coface_ask_dvd hp hq hz hi hl hd)

end A211384Rounding
#print axioms A211384Rounding.coface_pitch_exact
#print axioms A211384Rounding.coface_ask_lower
