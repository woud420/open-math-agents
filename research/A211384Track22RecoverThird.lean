import A211384Track22RecoverSingle

/-!
# The tripling comparison before an odd starting point
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem before_half (ha : Prior n)
    (hn : p*x < n) (hl : Q p x ≤ b) (hp : 3 ≤ p) (hx : 4 ≤ x) :
    Q 2 (x/2) ≤ b := by
  have hh := Nat.mul_le_mul_right x hp
  exact (triple_bridge ha (by omega : 0 < x) (by omega : 1 < x/2)
    (by omega) (by omega) (by omega)).trans hl

theorem Miss.odd_start (h : Miss n p x w b) (ha : Prior n)
    (hn : p*x < n) (hl : Q p x ≤ b) (hp : 3 ≤ p) (hx : 4 ≤ x)
    (hi : ¬2 ∣ x ∨ 2 ≤ w) :
    ¬2 ∣ x ∧ ¬x.Prime ∧ b*(a (x/2+1)-a (x/2)) < a x-a (x-1) := by
  have he := before_half ha hn hl hp hx
  have ht := h.cutoff
  have hg := h.every_divisor (show x < 2*(x/2+1) by omega) (by omega)
    (by omega : 0 < x/2+1) (by omega) (Nat.dvd_mul_left ..)
  have hu := Nat.mul_le_mul_right (a (x/2)) he
  rw [quot] at hu
  have hv := Nat.mul_le_mul_left b (increases (x/2)).le
  have ho : ¬2 ∣ x := by
    intro hd
    rw [show 2*(x/2)=x by omega] at hu
    omega
  rw [show 2*(x/2)=x-1 by omega] at hu
  have hs := q_pos (by decide : 0 < 2) (by omega : 0 < x/2)
  have hh := Nat.le_mul_of_pos_right b (by have := increases (x/2);omega :
    0 < a (x/2+1)-a (x/2))
  rw [Nat.mul_sub] at hh
  refine ⟨ho,?_,by rw [Nat.mul_sub];omega⟩
  intro hc
  have := prime_step (prime_iff.mpr hc) (by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.before_half
#print axioms A211384Rounding.LastFall.Miss.odd_start
