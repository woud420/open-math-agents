import A211384Track22RecoverShorePeak

/-!
# A large fall requiring a superlinear recovery in the wide part of the slow case
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem shore_jump (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q → Shore z q →
      ∃ i, z < i ∧ 4*i ≤ 3*q ∧ ShiftTriple i ∧ Q 2 i < Q 2 (i-1) ∧
        a (9*(q/12)) ≤ 6*a i ∧ c*a z < a i-a (i-1) ∧
        c*z*Q 2 i < Q 2 z ∧
        ∀ v, 3*z ≤ v → v < 3*q → Q 2 z < Q 2 v ∧
          (¬ Earlier n → Q 2 z < bothBounds n 2 i (Q 2 i) (v-i)) := by
  filter_upwards [shore_mass (24*(c+4))] with z hz
  intro n q h he
  have ha := hz n q h he
  have hi := h.high
  have hw := h.wide
  have hn := h.first.binary.1
  obtain ⟨_,hb,hc,hd⟩ := h.shore_width
  let t := 9*(q/12)
  have ht : 4*t ≤ 3*q := by unfold t;omega
  have hu := (term_mono (by omega : 2*t ≤ 3*q/2)).trans_lt
    (h.first.slow_side h.prime (by omega) hw h.drop).2
  have hx : 12*a z+12*z*((c+4)*a z) < a t := by
    apply lt_of_le_of_lt _ ha
    rw [←Nat.mul_assoc (12*z),←Nat.add_mul]
    apply Nat.mul_le_mul_right
    have hv := Nat.le_mul_of_pos_right z (show 0 < c+4 by omega)
    nlinarith
  obtain ⟨i,hl,hr,hf,hg,hj⟩ := shore_peak (by omega) hb hc.le hu.le hx
  have hm := (h.shore_cost ht hr hg)
  have hk : c*z*Q 2 i < Q 2 z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=24*a z)
    calc
      _ = Q 2 i*(24*c*z*a z) := by ring
      _ ≤ Q 2 i*a t := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24
          (Nat.le_add_right c 4)))).trans ha.le)
      _ < _ := hm.trans_eq (by ring)
  have hs : ShiftTriple i := by
    by_contra hh
    have hh' := h.first.simple_modulus (by omega) (by omega) (by omega : i ≤ 2*z) hh
    have hv := step_le (by omega : 3 ≤ i)
    rw [Nat.add_mul] at hj
    omega
  refine ⟨i,hl,by omega,hs,hf,hg,(Nat.mul_le_mul_right _
    (Nat.le_add_right c 4)).trans_lt hj,hk,fun v hv hh => ?_⟩
  exact ⟨(h.first.binary_band hl (by omega) hv hh).2.2,fun h' =>
    (h.first.all_returns hl (by omega) hv hh h').2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shore_jump
