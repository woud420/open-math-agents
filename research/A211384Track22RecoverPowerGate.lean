import A211384Track22RecoverPowerRepeat

/-!
# A uniform cutoff for the smaller prime factor of every selected large semiprime jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {m e : ℕ}

structure PowerGate (z m : ℕ) : Prop where
  high : abovePower (z/2^m)
  cost : (36*2^m*a (2^m))^4352 ≤ z/2^m
  enough : 4352+1 ≤ m

theorem power_gate_at (h : 4352+1 ≤ m)
    (hz : max (2^(2^(1024+1))) ((36*2^m*a (2^m))^4352)*2^m ≤ z) :
    PowerGate z m := by
  have hh := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr hz
  obtain ⟨hh₁,hh₂⟩ := max_le_iff.mp hh
  have he {v : ℕ} (hi : 2^v ≤ z/2^m) := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  exact ⟨he hh₁,hh₂,h⟩

theorem gate_cost_bound (hd : 0 < d) (hz : z ≤ i) (he : e+1 ≤ m)
    (hc : (36*d*a d)^e ≤ z/d) :
    (18*z*a d)^e ≤ (i/d)^m := by
  have hh := hc.trans (Nat.div_le_div_right hz)
  have hb : 0 < i/d := lt_of_lt_of_le (Nat.pow_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) hd) (positive hd))) hh
  have ht := Nat.lt_div_mul_add (a:=i) hd
  have hw := Nat.le_mul_of_pos_left d hb
  have hk : 18*z*a d ≤ 36*d*a d*(i/d) := by
    have ha := Nat.mul_le_mul_right (a d) (show 18*z ≤ 36*(i/d*d) by omega)
    exact ha.trans_eq (by ring)
  refine (Nat.pow_le_pow_left hk _).trans ?_
  rw [Nat.mul_pow]
  exact (Nat.mul_le_mul_right _ hh).trans
    ((show i/d*(i/d)^e = (i/d)^(e+1) from Nat.pow_succ'.symm).le.trans
      (Nat.pow_le_pow_right hb he))

theorem FirstTie.gate_split (h : FirstTie n z x y) (hg : PowerGate z m)
    (hi : z ≤ i) (hn : i < n) (he : i=r*s)
    (hr : 3*2^m ≤ r) (hs : 3*2^m ≤ s) :
    18*z*(a r*a s) ≤ a i :=
  h.power_price hn he hr hs (by have := hg.enough;omega)
    (hg.high.up (Nat.div_le_div_right hi)) (gate_cost_bound (Nat.two_pow_pos m) hi
      hg.enough hg.cost)

theorem PaidFall.fixed (hi : PaidFall z t i) (ht : FirstTie n z x y) (hg : PowerGate z m)
    (hl : 2*t ≤ 3*z) (hr : r.Prime) (hs : s.Prime) (he : i=r*s) (hh : r ≤ s) :
    r < 3*2^m := by
  have hn := ht.floor
  have hx := hi.left
  have hy := hi.right
  have hz := ht.after_two
  have hj := step_le (show 3 ≤ i by omega)
  have hu := semi_mod (prime_iff.mpr hr) (prime_iff.mpr hs)
  rw [←he] at hu
  have hv := hi.jump.trans_le (Nat.mul_le_mul_left _
    (show a i-a (i-1) ≤ a r*a s by omega))
  exact lt_of_not_ge fun ha =>
    hv.not_ge ((ht.gate_split hg hx.le (by omega) he ha (ha.trans hh)).trans (term_mono hy))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_gate_at
#print axioms A211384Rounding.LastFall.gate_cost_bound
#print axioms A211384Rounding.LastFall.FirstTie.gate_split
#print axioms A211384Rounding.LastFall.PaidFall.fixed
