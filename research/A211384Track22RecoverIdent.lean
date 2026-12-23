import A211384Track22RecoverPrice

/-!
# The exact pair of quotients when the successor of the half index is prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem Miss.prime_half (h : Miss n 2 x w b) (hu : Below 2 x w b)
    (hx : 5 ≤ x) (hi : x.Prime) (hr : 2*r+1 = x) (hb : 2*w ≤ b)
    (hp : (r+1).Prime) :
    ∃ t d, 0 < t ∧ 0 < d ∧ d ≤ 2*w ∧ 3 ∣ d ∧
      Q 2 r = t*a (r+1)+d ∧ Q 2 (r+1) = t*a r+d ∧
      3*b < Q 2 (r+1) := by
  obtain ⟨hh,_⟩ := h.binary_price hu hx hi hr hb
  have hg := h.binary_gap hx hi hr
  have he := prime_step (prime_iff.mpr hp) (by omega)
  rw [Nat.add_sub_cancel] at he
  have hs := strict_index (show 2*r < 2*(r+1) by omega)
  let d := a (2*(r+1)) - a (2*r)
  let t := Q 2 r-Q 2 (r+1)
  have ht : 0 < t := by unfold t;omega
  have ha : Q 2 (r+1) = t*a r+d := by
    unfold t d
    have hu' := quot 2 (r+1)
    rw [he,Nat.mul_add,Nat.mul_one] at hu'
    have hq := Nat.mul_le_mul_right (a r) hh.le
    rw [quot] at hq
    rw [Nat.sub_mul,quot]
    omega
  refine ⟨t,d,ht,by unfold d;omega,hg.1,hg.2,?_,ha,?_⟩
  · rw [he,Nat.mul_add,Nat.mul_one]
    unfold t at *
    omega
  have hv := (odd_prime_binary hp (by omega)).1
  have hm := pitch (by decide : 1 < 2) (by omega : 0 < r+1)
  rw [hv] at hm
  have hw := h.prime_first hx hi
  have hj := Nat.mul_le_mul_left b (covers_one (show x < 2*(r+1) by omega)
    (show 2*(r+1) ≤ x+w by omega) modulus)
  rw [←hm] at hj
  apply Nat.lt_of_mul_lt_mul_right (a:=a (r+1))
  rw [quot,Nat.mul_assoc,Nat.mul_left_comm]
  exact (hj.trans_lt h.small).trans_le (term_mono (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.prime_half
