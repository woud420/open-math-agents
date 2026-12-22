import A211384Track22ActualCeiling

/-!
# The comparison across the two neighbors of 3z
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.straddle_three (h : FirstTilt n z (3*z) (3*z)) :
    a (3*z-1)*a (3*z+1) < a (3*z)*(Q 3 (3*z)*a z) := by
  obtain ⟨hn,hd,_⟩ := h.square_three
  have hz := h.base
  have hv := h.previous hz (by omega : 2*z ≤ 3*z-1) (by omega : 3*z ≤ 3*z+1)
    (by omega : n-1<n) (by
      rw [Nat.sub_add_cancel (by omega),Nat.sub_mul,Nat.one_mul,Nat.mul_add,
        Nat.mul_one,Nat.mul_mul_mul_comm,←Nat.mul_assoc,show 3*3=9 by decide]
      have hb := Nat.mul_le_mul_right z (show 9 ≤ n by omega)
      rw [hn] at hb ⊢
      omega)
  have he := Nat.mul_lt_mul_of_pos_right
    (by have := gap (by omega : n-1 ≤ n); omega : a (n-1)<a n)
    (positive (by omega : 0 < z))
  rw [show n=3*(3*z) by omega,←quot 3 (3*z),Nat.mul_comm (Q _ _),Nat.mul_assoc] at he
  rw [show n=3*(3*z) by omega] at hv
  exact hv.trans_lt he

theorem side_gap (hb : t < u)
    (hu : u*x ≤ k*x + y) (hf : k*k ≤ u)
    (hs : y*z < (u*x)*(t*x)) :
    z < u*x + k*x := by
  apply lt_of_not_ge
  intro hn
  have ht := hs.not_ge
  apply ht
  have hg : u*t + k*k ≤ u*u := by
    have hi := Nat.mul_le_mul_left u (show t+1 ≤ u from hb)
    rw [Nat.mul_add,Nat.mul_one] at hi
    omega
  have hg' := Nat.mul_le_mul_right (x*x) hg
  rw [Nat.add_mul,Nat.mul_mul_mul_comm u t,Nat.mul_mul_mul_comm k k,Nat.mul_mul_mul_comm u u] at hg'
  have ho : k*x ≤ u*x := Nat.mul_le_mul_right x ((Nat.le_mul_self k).trans hf)
  have he : (u*x-k*x)*(u*x+k*x)+k*x*(k*x) = u*x*(u*x) := by
    have hsm := Nat.mul_le_mul_right (k*x) ho
    have hsl := Nat.mul_le_mul_right (u*x) ho
    rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul]
    rw [Nat.mul_comm (k*x) (u*x)] at hsl ⊢
    omega
  have hy : u*x-k*x ≤ y := by omega
  exact (show u*x*(t*x) ≤ (u*x-k*x)*(u*x+k*x) by omega).trans
    (Nat.mul_le_mul hy hn)

theorem FirstTilt.small_right (h : FirstTilt n z (3*z) (3*z))
    (hf : K 3 z * K 3 z ≤ Q 3 z) :
    a (3*z+1) - a (3*z) < modulus (3*z) := by
  have hz := h.base
  obtain ⟨hn,hd,_⟩ := h.square_three
  have hh := h.straddle_three
  rw [←quot 3 z] at hh
  have hv := step_le (by omega : 3 ≤ 3*z)
  have hb : Q 3 z*a z ≤ K 3 z*a z + a (3*z-1) := by
    rw [quot,pitch (by decide) (by omega)]
    omega
  have hi := side_gap hd hb hf hh
  rw [quot,pitch (by decide) (by omega)] at hi
  have := modulus_pos (3*z)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.straddle_three
#print axioms A211384Rounding.LastFall.side_gap
#print axioms A211384Rounding.LastFall.FirstTilt.small_right
