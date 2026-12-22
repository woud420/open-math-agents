import A211384Track22ActualPair

/-!
# Forcing the growth at all intermediate indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- A nonexceptional composite has a second unit of growth strictly below n. -/
def fee (n t : ℕ) : ℕ :=
  if 26 ≤ t ∧ t < n ∧ ¬ t.Prime then 2 else 1

theorem fee_pos (n t : ℕ) : 0 < fee n t := by unfold fee; split <;> omega

theorem fee_bound (he : ¬ Earlier n) (t : ℕ) :
    a t + fee n (t+1) ≤ a (t+1) := by
  have hs := increases t
  unfold fee
  split
  · rename_i H
    obtain ⟨hl,ht,hc⟩ := H
    by_contra hx
    apply he
    exact ⟨t+1,ht,by omega,hc,by omega,by omega, by rw [←a_eq,←a_eq,Nat.add_sub_cancel]; omega⟩
  exact hs

/-- Scan the intervening moduli starting with the proposed lower bound b at x. -/
def scan (n x b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 =>
    let t := x+k+1
    ((scan n x b k + (fee n t-1))/modulus t+1)*modulus t

theorem scan_le (he : ¬ Earlier n) (hx : 2 ≤ x) (hb : b ≤ a x) (k : ℕ) :
    scan n x b k ≤ a (x+k) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    have hd := modulus_dvd (show 3 ≤ x+k+1 by omega)
    have hi := fee_bound he (x+k)
    have hf := fee_pos n (x+k+1)
    have hu : scan n x b k + (fee n (x+k+1)-1) < a (x+k+1) := by omega
    obtain ⟨r,hr⟩ := hd
    rw [hr,Nat.mul_comm (modulus _)] at hu
    have hv := (Nat.div_lt_iff_lt_mul (modulus_pos _)).mpr hu
    unfold scan
    rw [←Nat.add_assoc x k 1,hr,Nat.mul_comm (modulus _)]
    exact Nat.mul_le_mul_right _ hv

theorem scan_min (n x b k : ℕ) : b+k ≤ scan n x b k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h := greedy_above (x:=scan n x b k+(fee n (x+k+1)-1))
      (modulus_pos (x+k+1))
    rw [scan]
    omega

def toll (n p i c : ℕ) :=
  scan n (p*(i-1)) (c*a (i-1)) p - c*a (i-1)

theorem toll_lower (n p i c : ℕ) : p ≤ toll n p i c := by
  have := scan_min n (p*(i-1)) (c*a (i-1)) p
  unfold toll
  omega

theorem toll_upper (he : ¬ Earlier n) (hp : 1 < p) (hi : 3 ≤ i)
    (hu : c ≤ Q p (i-1)) : c*a (i-1)+toll n p i c ≤ Q p i*a i := by
  have hb := Nat.mul_le_mul_right (a (i-1)) hu
  rw [quot] at hb ⊢
  have ht := Nat.le_mul_of_pos_left (i-1) (show 0 < p by omega)
  have hx := scan_le he (show 2 ≤ p*(i-1) by omega) hb p
  rw [←Nat.mul_succ, show (i-1).succ = i by omega] at hx
  unfold toll
  have := scan_min n (p*(i-1)) (c*a (i-1)) p
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.fee_bound
#print axioms A211384Rounding.LastFall.scan_le
#print axioms A211384Rounding.LastFall.scan_min
#print axioms A211384Rounding.LastFall.toll_lower
#print axioms A211384Rounding.LastFall.toll_upper
