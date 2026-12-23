import A211384Track22RecoverLimit

/-!
# A shortfall across an even index forces a decrease from half the starting point
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem covers_one (hi : x < i) (hl : i ≤ x+w) (f : ℕ → ℕ) :
    f i ≤ accumulated f x w := by
  unfold accumulated
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun k => f (x+k+1))
    (show ({i-x-1} : Finset ℕ) ⊆ range w by simp;omega) (by intros;omega)
  rwa [sum_singleton,show x+(i-x-1)+1=i by omega] at he

theorem Miss.every_divisor (h : Miss n p x w b)
    (hi : x < i) (hl : i ≤ x+w) (hd : 0 < d) (hd' : d < i) (ht : d ∣ i) :
    b*a d < a x := by
  have he : a d ∣ modulus i :=
    (part_spec _ _ _).mp (dvd_refl _) d hd hd' ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_left b
    ((Nat.le_of_dvd (modulus_pos _) he).trans (covers_one hi hl modulus))) h.small

theorem Miss.even_index (h : Miss n p x w b) (hd : x < 2*d) (ht : 2*d ≤ x+w)
    (hl : Q p x ≤ b) (hp : 2 ≤ p) :
    Q 2 x < Q 2 d ∧ a (p*x)*a d < a x*a x := by
  have hs := h.start
  have hh := h.every_divisor hd ht (by omega : 0 < d) (by omega) (Nat.dvd_mul_left d 2)
  have he := (Nat.mul_le_mul_right (a d) hl).trans_lt hh
  have ha := Nat.mul_le_mul_right x hp
  have hc : Q 2 x ≤ Q p x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < x))
    rw [quot,quot]
    exact term_mono ha
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a d)
    rw [quot 2 d]
    exact ((Nat.mul_le_mul_right _ hc).trans_lt he).trans_le (term_mono hd.le)
  have hv := Nat.mul_lt_mul_of_pos_right he (positive (by omega : 0 < x))
  rwa [Nat.mul_right_comm,quot] at hv

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.covers_one
#print axioms A211384Rounding.LastFall.Miss.every_divisor
#print axioms A211384Rounding.LastFall.Miss.even_index
