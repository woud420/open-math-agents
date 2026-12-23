import A211384Track22ActualSixSmall

/-!
# Locking the earlier quotients when the terminal interval is short
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem narrow_order (hb : i ≤ j) (hc : Q p j ≤ b)
    (hw : b*(a j-a i) < a i) : Q p i ≤ Q p j := by
  have hd := Nat.mul_le_mul_right (a j-a i) hc
  rw [Nat.mul_sub,quot] at hd
  have ht := term_mono (Nat.mul_le_mul_left p hb)
  by_contra! he
  have hs := Nat.mul_le_mul_right (a i) (show Q p j+1 ≤ Q p i by omega)
  rw [Nat.add_mul,Nat.one_mul,quot] at hs
  omega

theorem FirstTilt.six_narrow (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    (Q 2 z+1)*(a (3*z-1)-a (3*z-3)) < a (3*z-3) := by
  obtain ⟨_,hl,hh⟩ := h.six_minimal_band hp hz hu hf
  have hw := (h.six_minimal_rise hp hz hu hf).2.1
  have hv := (h.six_extra hp hz hu).2.1
  have hs := h.six_binary_bound hz
  have ha := Nat.mul_lt_mul_of_pos_left
    (show a (3*z-1)-a (3*z-3) < a (z-1) by omega)
    (show 0 < Q 2 z+1 by omega)
  have ht := Nat.mul_le_mul_right (a (z-1)) (show Q 2 z+1 ≤ Q 3 (z-1) by omega)
  rw [quot,show 3*(z-1)=3*z-3 by omega] at ht
  exact ha.trans_le ht

theorem FirstTilt.six_pre_chain (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    Q 2 (z-1) ≤ Q 2 (3*(z-1)) ∧ Q 2 (3*(z-1)) ≤ Q 2 (3*z-2) ∧
      Q 2 (3*z-2) ≤ Q 2 z+1 := by
  have hn := h.six_eq
  have he := (h.six_extra hp hz hu).1
  have hw := h.six_narrow hp hz hu hf
  have hx := term_mono (show 3*z-3 ≤ 3*z-2 by omega)
  have hi := term_mono (show 3*z-2 ≤ 3*z-1 by omega)
  have h₁ := narrow_order (by omega : 3*z-2 ≤ 3*z-1) he.le
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hx _)).trans_lt (hw.trans_le hx))
  have h₂ := narrow_order (by omega : 3*z-3 ≤ 3*z-2) (h₁.trans he.le)
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hi _)).trans_lt hw)
  rw [show 3*(z-1)=3*z-3 by omega]
  exact ⟨h.binary_pre (by omega) (by omega) (by omega),h₂,h₁.trans he.le⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.narrow_order
#print axioms A211384Rounding.LastFall.FirstTilt.six_narrow
#print axioms A211384Rounding.LastFall.FirstTilt.six_pre_chain
