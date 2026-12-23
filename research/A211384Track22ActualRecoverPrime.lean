import A211384Track22ActualRecoverStart

/-!
# At a recovery with a skipped grid level the preceding jump exceeds the half term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem binary_skip (hi : 3 ≤ i) (hl : Q 2 (i-1) < b)
    (hd : K 2 i ∣ b) (hu : b < Q 2 i) :
    a i < a (2*i-1)-a (2*i-2) ∧ a i < modulus (2*i-1) := by
  have hh := recover_floor (by decide : 1 < 2) hi hd hu
  have hx := q_pos (by decide : 0 < 2) (by omega : 0 < i-1)
  have hv := Nat.mul_le_mul_right (a i) hl
  change (Q 2 (i-1)+1)*a i ≤ b*a i at hv
  rw [Nat.add_mul,Nat.one_mul] at hv
  have ha := gap (Nat.sub_le i 1)
  have hs := Nat.mul_lt_mul_of_pos_left (show a (i-1) < a i by omega) hx
  rw [quot 2 (i-1),show 2*(i-1)=2*i-2 by omega] at hs
  have hm := step_le (by omega : 3 ≤ 2*i-1)
  rw [show 2*i-1-1=2*i-2 by omega] at hm
  omega

theorem recover_inner (hi : 3 ≤ i) (hl : Q 2 (i-1) < b)
    (hd : K 2 i ∣ b) (hu : b < Q 2 i) :
    ¬(2*i-1).Prime ∧ ∀ r k : ℕ, r.Prime → 2*i-1 ≠ r^(k+1) := by
  have hx := binary_skip hi hl hd hu
  have ha := above (show 1 < i by omega)
  constructor
  · intro he
    have hh := prime_step (prime_iff.mpr he) (by omega)
    rw [show 2*i-1-1=2*i-2 by omega] at hh
    omega
  intro r k hr he
  rw [Nat.pow_succ'] at he
  have hh := Nat.mul_le_mul_right (r^k) hr.two_le
  have hf := term_mono (by omega : r^k ≤ i)
  have hg := power_modulus (prime_iff.mpr hr) k
  rw [←he] at hg
  omega

theorem recover_semiprime (h : Prior n) (hi : 196000 ≤ i) (hn : i < n)
    (hl : Q 2 (i-1) < b) (hd : K 2 i ∣ b) (hu : b < Q 2 i)
    (hr : r.Prime) (hs : s.Prime) (hx : r ≤ s) (he : r*s=2*i-1) :
    r=3 ∧ s ≤ i ∧ a i < 4*a s := by
  have hh := (binary_skip (by omega) hl hd hu).2
  have ht := semi_mod (prime_iff.mpr hr) (prime_iff.mpr hs)
  rw [he] at ht
  have hv : 625 ≤ s := by
    by_contra! hg
    have := Nat.mul_lt_mul_of_lt_of_lt (hx.trans_lt hg) hg
    omega
  have hm : r < 5 := by
    by_contra! hg
    have := shift_grid_two h hv hg (by omega : 5*(2*i-1) ≤ 12*i) he hn
    omega
  have hf : ¬ 2 ∣ r := fun hw =>
    (show ¬2 ∣ 2*i-1 by omega) (he ▸ Nat.dvd_trans hw (Nat.dvd_mul_right ..))
  have : r=3 := by have := hr.two_le;omega
  subst r
  rw [show a 3=4 by decide] at ht
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_skip
#print axioms A211384Rounding.LastFall.recover_inner
#print axioms A211384Rounding.LastFall.recover_semiprime
