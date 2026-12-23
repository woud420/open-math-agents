import A211384Track22RecoverOptimalPair

/-!
# Twin endpoints force a nonsquarefree base and a second large step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.twin_squarefree (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) : ¬Squarefree z := by
  have hz := h.after_two
  have ht := h.twin_band hp hq
  intro he
  have hd : z ∣ x+1 := he.isRadical _ _ (h.twin_product hq).2
  obtain ⟨k,hk⟩ := hd
  have hl : 3 < k := Nat.lt_of_mul_lt_mul_left (by
    rw [Nat.mul_comm z 3,←hk];exact ht.1 : z*3 < z*k)
  have hr : k < 4 := Nat.lt_of_mul_lt_mul_left (by
    rw [Nat.mul_comm z 4,←hk];exact ht.2 : z*k < z*4)
  omega

theorem twin_margin (hh : 2*b ≤ c) (hl : 9 ≤ b) :
    5*((b+1)*(c+1)) ≤ 3*c^2 := by
  nlinarith only [hh,hl,Nat.mul_le_mul_right c hh, Nat.mul_le_mul_left b hh,
    Nat.mul_le_mul_right c hl]

theorem BestTie.twin_growth (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) : 5*a z < 3*a (z+1) := by
  have hz := h.after_two
  have ht := h.twin_band hp hq
  have hb := h.left
  have hh := (h.twin_reset hp hq).1
  have hn := (h.twin_square hp hq).2
  have hs := prime_step (prime_iff.mpr hp) (by omega)
  have hr := prime_step (prime_iff.mpr hq) (by omega)
  rw [show x+2-1=x+1 by omega] at hr
  have hl := above (show 1 < x-1 by omega)
  have hx := twin_margin hh (by omega)
  rw [←hs,←hr] at hx
  have hu := (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 5)).trans_le (by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hx : 5*(a x*a (x+2)*a (z+1)) ≤ 3*a (x+1)^2*a (z+1))
  rw [Nat.mul_left_comm,Nat.mul_comm 3, Nat.mul_assoc] at hu
  exact Nat.lt_of_mul_lt_mul_left hu

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_squarefree
#print axioms A211384Rounding.LastFall.twin_margin
#print axioms A211384Rounding.LastFall.BestTie.twin_growth
