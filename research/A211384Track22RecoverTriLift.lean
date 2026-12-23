import A211384Track22RecoverTriHalf

/-!
# The earlier tripling comparison pays for the entire prime increment
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.tri_lift (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q) :
    (Q 2 z+1)*a q < a (3*(q-1)) := by
  let b := (2*z+2)/3
  have he := orbit_even_pred (prime_iff.mpr hp) (by omega)
  obtain ⟨k,hk⟩ := he
  have hn := h.binary.1
  have hb : 2 < b := by unfold b;omega
  have ha : b < z := by unfold b;omega
  have h₀ : 2*b ≤ q-1 := by unfold b;omega
  have hg := h.lower_odd (by decide : 3 ≤ 3) hb h₀ (by omega)
  have hl := term_mono (show 2*z ≤ 3*b by unfold b;omega)
  rw [←quot 2 z,←quot 3 b] at hl
  have hx := strict_index ha
  have ht := strict_index (by omega : z < q-1)
  have hs := Nat.mul_le_mul_right (a (q-1)) hg
  rw [Nat.add_mul,Nat.one_mul,quot 3 (q-1)] at hs
  have hh := Nat.mul_le_mul_left (Q 2 z) (show a b+1 ≤ a z by omega)
  rw [Nat.mul_add,Nat.mul_one] at hh
  have hw := Nat.mul_le_mul_left (Q 2 z) hx.le
  have hv := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left hx (q_pos (by decide : 0 < 2) (by omega : 0 < z))).trans_le hl)
  have hr := Nat.mul_le_mul_left (Q 3 b-Q 2 z) (show a b+2 ≤ a (q-1) by omega)
  rw [Nat.mul_add] at hr
  have hh₂ := Nat.mul_le_mul_right 2 (show 1 ≤ Q 3 b-Q 2 z by omega)
  have hj := Nat.mul_le_mul_right (a b) hv.le
  have hj' := Nat.mul_le_mul_right (a (q-1)) hv.le
  rw [Nat.sub_mul _ _ (a b),Nat.sub_mul _ _ (a (q-1))] at hr
  rw [prime_step (prime_iff.mpr hp) (by omega),Nat.add_mul,Nat.one_mul,
    Nat.mul_add,Nat.mul_one]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_lift
