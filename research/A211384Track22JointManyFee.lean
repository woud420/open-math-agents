import A211384Track22JointManyBlock

/-!
# The bound from an arbitrary number of deletion quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l : List Nat}

set_option exponentiation.threshold 12000

theorem ManyLayout.fee_bound (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*(p*A)<n)
    (hd : HighAt A d) (hp : 100000000000≤p.log2) (hb : 0<b)
    (hm : Q p A≤b*fee p l) : Q 2 d≤b^(100000000*2^(l.length+30)) := by
  obtain ⟨k,hk,h₁,h₂⟩ := many_block hp
  have hp' := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) h₁
  have hA := Nat.le_mul_of_pos_left A hp'
  obtain ⟨s,hs,ht,hc⟩ := h.combined hn (by omega) hd hb hp' hk h₂
  have hw : 0<fiveWidth := by decide
  have ho : ¬2∣fiveWidth := by decide
  have hi := hn.layout_insert hd hw ho ht (many_room hs hk h₁) hh
  have he := Nat.pow_le_pow_left (Nat.le_trans hi hm) manyScale
  rw [Nat.mul_pow,Nat.mul_pow] at he
  rw [Nat.one_pow,Nat.mul_one] at hc
  have hv := Nat.le_trans he (Nat.mul_le_mul_left _ hc)
  rw [Nat.mul_comm (fee fiveWidth s^manyScale),←Nat.mul_assoc] at hv
  have hu := Nat.le_of_mul_le_mul_right hv (Nat.pow_pos (fee_pos_of_bounds hw ht))
  exact many_cancel hb (q_pos (by decide) (by have := hd.large;omega)) (by omega)
    (by decide : 0<manyScale) (Nat.pow_pos (by decide : 0<2)) hu

end A211384Rounding
#print axioms A211384Rounding.ManyLayout.fee_bound
