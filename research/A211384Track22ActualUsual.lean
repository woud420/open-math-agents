import A211384Track22ActualSmall

/-!
# Neighboring tripling quotients and the first failure at 3,3
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.narrow (h : FirstTilt n z (3*z) (3*z)) :
    0 < Q 3 z - Q 3 (3*z) ∧ Q 3 z - Q 3 (3*z) < K 3 z := by
  have hz := h.base
  obtain ⟨_,hd,_,_,he⟩ := h.square_three
  rw [←pitch (by decide : 1 < 3) (by omega)] at he
  exact ⟨by omega,Nat.lt_of_mul_lt_mul_right he⟩

theorem no_pure_three (h : FirstTilt n z (3*z) (3*z)) (he : 3^k=z) : False := by
  have hz := h.base
  have hn := h.narrow
  have hp := power_modulus (prime_iff.mpr (by decide : Nat.Prime 3)) k
  rw [he,←pitch (by decide : 1 < 3) (by omega)] at hp
  have hg := Nat.le_of_mul_le_mul_right (hp.le.trans (Nat.one_mul _).symm.le)
    (positive (by omega : 0 < z))
  omega

theorem FirstTilt.triple_price (h : FirstTilt n z (3*z) (3*z)) :
    (Q 3 (3*z-1) - Q 3 (3*z)) * (Q 3 z - K 3 z) < Q 3 (3*z) * K 3 z := by
  have hz := h.base
  obtain ⟨_,hd,hh,_⟩ := h.square_three
  have ht := capacity (by decide : 0 < 3) (by omega : 3 ≤ 3*z)
    (by omega : Q 3 (3*z) + (Q 3 (3*z-1) - Q 3 (3*z)) ≤ Q 3 (3*z-1))
    (Nat.le_refl _)
  have ha : (Q 3 z-K 3 z)*a z ≤ a (3*z-1) := by
    rw [Nat.sub_mul,quot,pitch (by decide) (by omega)]
    have := step_le (by omega : 3 ≤ 3*z)
    omega
  have hb := (Nat.mul_le_mul_left (Q 3 (3*z-1) - Q 3 (3*z)) ha).trans_lt
    ((Nat.lt_add_of_pos_right (positive (by decide : 0 < 3))).trans_le ht)
  rw [←pitch (by decide : 1 < 3) (by omega),←Nat.mul_assoc,←Nat.mul_assoc] at hb
  exact Nat.lt_of_mul_lt_mul_right hb

theorem FirstTilt.triple_near (h : FirstTilt n z (3*z) (3*z))
    (hk : K 3 z * (K 3 z + 1) ≤ Q 3 z) :
    Q 3 (3*z-1) - Q 3 (3*z) ≤ K 3 z := by
  obtain ⟨_,hd,_,_⟩ := h.square_three
  have ht := h.triple_price
  by_contra! h'
  have he := (Nat.mul_le_mul_right (Q 3 z-K 3 z)
    (show K 3 z+1 ≤ Q 3 (3*z-1) - Q 3 (3*z) from h')).trans_lt ht
  have hh := he.trans_le (Nat.mul_le_mul_right _ hd.le)
  rw [Nat.mul_sub,Nat.mul_comm (K 3 z + 1) (K 3 z),Nat.add_mul,Nat.one_mul,
    Nat.mul_comm _ (Q _ _)] at hh
  omega

theorem FirstTilt.prime_three (h : FirstTilt n z (3*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) :
    Q 3 z - Q 3 (3*z) ≤ 3 ∧ Q 3 (3*z-1) - Q 3 (3*z) ≤ 4 := by
  have hm := semi_mod (prime_iff.mpr (by decide : Nat.Prime 3)) (prime_iff.mpr hp)
  rw [←pitch (by decide : 1 < 3) (by omega),show a 3=4 by decide] at hm
  have hk := Nat.le_of_mul_le_mul_right hm (positive (by omega))
  have hd := h.narrow
  have hn := h.floor
  have hu := (h.by_two hz (by omega)).trans (term_mono (by omega : 2*z ≤ 3*z))
  rw [←quot 3 z] at hu
  have := Nat.le_of_mul_le_mul_right hu (positive (by omega))
  have hv := Nat.mul_le_mul hk (show K 3 z+1 ≤ 5 by omega)
  exact ⟨by omega,(h.triple_near (by omega)).trans hk⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.narrow
#print axioms A211384Rounding.LastFall.no_pure_three
#print axioms A211384Rounding.LastFall.FirstTilt.triple_price
#print axioms A211384Rounding.LastFall.FirstTilt.triple_near
#print axioms A211384Rounding.LastFall.FirstTilt.prime_three
