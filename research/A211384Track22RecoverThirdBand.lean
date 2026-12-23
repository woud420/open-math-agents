import A211384Track22RecoverFirstExclude

/-!
# Seven possible tripling quotients at the forced jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.third_band (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 150 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z) :
    2*Q 2 z-2 ≤ Q 3 (2*z-1) ∧ Q 3 (2*z-1) ≤ 2*Q 2 z+4 := by
  have ht := h.strict_six hd
  have hv := (ht.six_extra hp hz hu).2.1
  have hh := (h.before_six (by omega : 2 < z-1) (by omega)).2.2.2
  have hm := ht.six_options hp hu.le
  have hw := ht.six_binary_bound hz
  have hh' := ht.six_loss
  have h₀ : Q 3 (2*z)=2*Q 2 z-2 := by omega
  have ha := Nat.mul_le_mul_right (a z) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at ha
  have hg := step_le (show 3 ≤ 2*z by omega)
  have he : (Q 2 z-3)*a z ≤ a (2*z-1) := by rw [Nat.sub_mul,quot];omega
  have hl := (Nat.mul_le_mul_left (Q 3 (2*z-1)) he).trans_lt (by
    rw [quot]; exact strict_index (by omega) :
    Q 3 (2*z-1)*a (2*z-1) < a (3*(2*z)))
  rw [←quot 3 (2*z),h₀,←quot 2 z,←Nat.mul_assoc,←Nat.mul_assoc] at hl
  have hi := Nat.lt_of_mul_lt_mul_right hl
  refine ⟨by omega,?_⟩
  by_contra! h'
  have hh'' := Nat.mul_le_mul_right (Q 2 z-3)
    (show 2*Q 2 z+5 ≤ Q 3 (2*z-1) by omega)
  have hs := Nat.sub_add_cancel (show 3 ≤ Q 2 z by omega)
  have ht' := Nat.sub_add_cancel (show 2 ≤ 2*Q 2 z by omega)
  nlinarith only [hh''.trans_lt hi,hs,ht',hw]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.third_band
