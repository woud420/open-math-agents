import A211384Track22RecoverRangeReturn

/-!
# Rounding losses at both ends of every required recovery
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

def aboveGate (p t u : ℕ) := gate p t u + K p t

theorem gate_next (hp : 1 < p) (ht : 3 ≤ t) (hu : u < Q p t) :
    u < aboveGate p t u ∧ aboveGate p t u ≤ Q p t := by
  have hh := pitch_pos hp (show 0 < t by omega)
  have hg : aboveGate p t u=(u/K p t+1)*K p t := by
    rw [aboveGate,gate,Nat.add_mul,Nat.one_mul]
  have hd := pitch_dvd hp ht
  have hx : u / K p t < Q p t / K p t := (Nat.div_lt_iff_lt_mul hh).mpr
    (by rw [Nat.div_mul_cancel hd];exact hu)
  rw [hg]
  exact ⟨(Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _),
    (Nat.mul_le_mul_right _ hx).trans (Nat.div_mul_le_self ..)⟩

theorem FirstTie.range_round (h : FirstTie n z (2*z) y)
    (hb : z < b) (hy : 3*b ≤ y) (ht : 3*z ≤ t) (hl : t < y) :
    Q 2 b ≤ gate 2 b (Q 2 y-1) ∧
    Q 2 z < aboveGate 2 t (Q 2 z) ∧
    aboveGate 2 t (Q 2 z) ≤ Q 2 t ∧
    aboveGate 2 t (Q 2 z)*a t < Q 2 y*a y := by
  have hz := h.after_two
  obtain ⟨h₀,_,h₂⟩ := h.binary_band hb hy ht hl
  have hh := gate_next (by decide : 1 < 2) (by omega : 3 ≤ t) h₂
  refine ⟨gate_lower (by decide) (by omega) (by omega),hh.1,hh.2,?_⟩
  have hv := Nat.mul_le_mul_right (a t) hh.2
  rw [quot] at hv ⊢
  exact hv.trans_lt (strict_index (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gate_next
#print axioms A211384Rounding.LastFall.FirstTie.range_round
