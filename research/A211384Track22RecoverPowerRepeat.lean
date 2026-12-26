import A211384Track22RecoverPowerIndex

/-!
# Iterating the polynomial comparison across a fixed number of doublings
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {e m : ℕ}

def abovePower (b : ℕ) := 2^(1024+1) ≤ Nat.log 2 b

theorem abovePower.up (h : abovePower b) (hh : b ≤ c) : abovePower c :=
  le_trans h (Nat.log_mono_right hh)

theorem polynomial_repeat (hp : ∀ v, b ≤ v → 2*v < n → v ≤ Q 2 v^e)
    (hn : 2^m*b < n) :
    b^m*a b^e ≤ a (2^m*b)^e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := Nat.le_mul_of_pos_left b (Nat.two_pow_pos m)
    rw [show 2^(m+1)=2*2^m from Nat.pow_succ',Nat.mul_assoc 2] at hn ⊢
    have he := hh.trans (hp _ hh hn)
    rw [show b^(m+1)=b*b^m from Nat.pow_succ',Nat.mul_assoc b]
    refine (Nat.mul_le_mul he (ih (by omega))).trans ?_
    rw [←Nat.mul_pow,quot]

theorem FirstTie.power_repeat (ht : FirstTie n z x y) (hb : abovePower b)
    (hn : 2^m*b < n) : b^m*a b^4352 ≤ a (2^m*b)^4352 :=
  polynomial_repeat (fun _ hh hv => (ht.polynomial (hb.up hh) hv).le) hn

theorem power_take (he : e ≠ 0) (hc : c^e ≤ b^m)
    (hh : b^m*a b^e ≤ a (2^m*b)^e) : c*a b ≤ a (2^m*b) :=
  (Nat.pow_le_pow_iff_left he).mp ((Nat.mul_pow c (a b) e).le.trans
    ((Nat.mul_le_mul_right _ hc).trans hh))

theorem FirstTie.power_price (ht : FirstTie n z x y) (hi : i < n)
    (he : i = r*s) (hr : 3*2^m ≤ r) (hs : 3*2^m ≤ s) (hm : 0 < m)
    (hb : abovePower (i/2^m)) (hd : (c*a (2^m))^4352 ≤ (i/2^m)^m) :
    c*(a r*a s) ≤ a i := by
  have hv := ht.rough_split hi he hr hs (Nat.one_lt_two_pow hm.ne')
  have hg := Nat.mul_div_le i (2^m)
  have hh := ht.power_repeat hb (hg.trans_lt hi)
  have hw := power_take (by decide : 4352 ≠ 0) hd hh
  refine (Nat.mul_le_mul_left c hv).trans ?_
  rw [Nat.mul_comm (a (i/2^m)),←Nat.mul_assoc]
  exact hw.trans (term_mono hg)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.abovePower.up
#print axioms A211384Rounding.LastFall.polynomial_repeat
#print axioms A211384Rounding.LastFall.FirstTie.power_repeat
#print axioms A211384Rounding.LastFall.power_take
#print axioms A211384Rounding.LastFall.FirstTie.power_price
