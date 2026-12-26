import A211384Track22RecoverPowerCrowd

/-!
# One forced drop and the step at the half index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem half_jump (ht : 2 ≤ t) (hs : s = 2*t-1)
    (hf : Q 2 t ≤ Q 2 (t-1)) (hu : a (s-1) < u*(a s-a (s-1))) :
    a (t-1) < u*(a t-a (t-1)) := by
  have hh := Nat.mul_le_mul_right (a (t-1)) hf
  rw [quot,show 2*(t-1)=s-1 by omega] at hh
  have hv := term_mono (by omega : s ≤ 2*t)
  have he : a s-a (s-1) ≤ Q 2 t*(a t-a (t-1)) := by
    rw [Nat.mul_sub,quot];omega
  have hh' := hh.trans_lt (hu.trans_le (Nat.mul_le_mul_left u he))
  rw [Nat.mul_left_comm u] at hh'
  exact Nat.lt_of_mul_lt_mul_left hh'

theorem mark_half (hp : p.Prime) (hl : 25 ≤ p) (hc : p%9=7)
    (hs : 3*s+1=4*p) (ht : 3*t=2*p+1)
    (ha : a s < 2*a p) (hu : Q 3 s ≤ u)
    (hf : Q 4 p ≤ Q 4 (p-1)) (hg : Q 2 t ≤ Q 2 (t-1)) :
    Q 3 s < Q 3 (s-1) ∧
    a (s-1) < u*(a s-a (s-1)) ∧ a (t-1) < u*(a t-a (t-1)) := by
  have h := (slow_prime_hit hp hl hc hs ha).resolve_left hf.not_gt
  have hw := old_cost (by decide : 1 < 3) (by omega) h
  have hw' := Nat.le_mul_of_pos_left (a (s-1)) (show 0 < Q 3 (s-1)-Q 3 s by omega)
  have := positive (by decide : 0 < 3)
  have hh := (by omega : a (s-1) < Q 3 s*(a s-a (s-1))).trans_le
    (Nat.mul_le_mul_right _ hu)
  exact ⟨h,hh,half_jump (by omega) (by omega) hg hh⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.half_jump
#print axioms A211384Rounding.LastFall.mark_half
