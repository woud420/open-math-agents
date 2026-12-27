import A211384Track22RecoverPriorFactor

/-!
# A quadratic lower bound on the bit length under Prior
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem prior_height_core (hi : 0 < i) (hl : 2^(3*i+1) ≤ x) (hn : x ≤ n)
    (h : Prior n) (hd : 2 < d) (hb : d ≤ 2^i) (hv : 2^i < Q 3 d^2) :
    2^(i*i) < a x^2 := by
  have hx : 3^i*(2^i+d) ≤ x := by
    calc
      _ ≤ (2^2)^i*(2*2^i) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _) (by omega)
      _ = 2^(3*i+1) := by
        rw [←Nat.pow_mul,←Nat.pow_succ',←Nat.pow_add]
        congr 1
        omega
      _ ≤ _ := hl
  have hh := prior_separated h (by omega : 1 < d) (Nat.two_pow_pos i) hx hn
  have he := (Nat.le_mul_of_pos_right _ (positive (Nat.two_pow_pos i))).trans hh
  rw [Nat.pow_mul]
  exact (Nat.pow_lt_pow_left hv hi.ne').trans_le (by
    rw [←Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul]
    exact Nat.pow_le_pow_left he _)

theorem prior_height :
    ∀ᶠ i : ℕ in atTop, ∀ n x, 2^(3*i+1) ≤ x → x ≤ n → Prior n →
      2^(i*i) < a x^2 := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp (prior_record 1 1 1 (by decide))
  filter_upwards [eventually_ge_atTop (w+1)] with i hi
  intro n x hl hn h
  obtain ⟨d,hd,hb,hv⟩ := hw (2^i) (le_trans (by omega : w ≤ i) Nat.lt_two_pow_self.le)
  rw [Nat.one_mul] at hb
  rw [Nat.one_mul,Nat.pow_one] at hv
  exact prior_height_core (by omega) hl hn h hd hb hv

theorem prior_bit_length :
    ∀ᶠ x : ℕ in atTop, ∀ n, Prior n → x ≤ n →
      2^((Nat.log 2 x)^2) < a x^32 := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp prior_height
  filter_upwards [eventually_ge_atTop (2^(3*w+16))] with x hx
  intro n h hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hx
  let i := (Nat.log 2 x-1)/3
  have hi : 3*i+1 ≤ Nat.log 2 x ∧ Nat.log 2 x ≤ 4*i ∧ w ≤ i := by
    unfold i;omega
  have hh := hw i hi.2.2 n x ((Nat.pow_le_pow_right (by decide : 0 < 2) hi.1).trans
    (Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hx)))) hn h
  have hv := Nat.pow_lt_pow_left hh (by decide : 16 ≠ 0)
  rw [←Nat.pow_mul,←Nat.pow_mul] at hv
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.pow_le_pow_left hi.2.1 2).trans_eq (by ring : (4*i)^2=i*i*16))).trans_lt hv

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_height_core
#print axioms A211384Rounding.LastFall.prior_height
#print axioms A211384Rounding.LastFall.prior_bit_length
