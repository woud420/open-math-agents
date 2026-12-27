import A211384Track22RecoverPriorPower

/-!
# Comparing a fixed higher scale against a later quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem prior_cap_low (h : Prior n) (hi : 1 < i)
    (hk : 0 < k) (hz : 2*k*i ≤ z) (hp : k < p) (hn : p*z ≤ n) :
    Q k i ≤ Q p z := by
  have hv := Nat.le_mul_of_pos_left i (by omega : 0 < 2*k)
  have hd := Nat.mul_le_mul_right z hp
  obtain ⟨v,ha,ho,ht,hh⟩ := odd_above (by omega : 0 < i) (by omega : 0 < z)
  have hy : k*(v*i) < p*z := by
    have hw := Nat.mul_lt_mul_of_pos_left hh hk
    rw [Nat.mul_add,←Nat.mul_assoc k 2,Nat.mul_comm k 2] at hw
    rw [Nat.succ_mul] at hd
    omega
  have hb := h.row hk ha hi (.inr ho) (hy.trans_le hn)
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0 < z by omega))
  rw [quot]
  exact (Nat.mul_le_mul hb (term_mono ht)).trans
    ((quot ..).le.trans (term_mono hy.le))

theorem prior_cap_repeat (h : Prior n) (hi : 1 < i) (hk : 0 < k)
    (hz : 2*(k^u*i) ≤ z) (hp : k < p) (hn : p*z ≤ n) :
    a (k^u*i) ≤ Q p z^u*a i := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hz
    have hs := Nat.le_mul_of_pos_left (k^u*i) hk
    have hv := hi.trans_le (Nat.le_mul_of_pos_left i (Nat.pow_pos hk : 0 < k^u))
    have hq := prior_cap_low h hv hk (by rwa [Nat.mul_assoc]) hp hn
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc,←quot]
    exact Nat.mul_le_mul hq (ih (by omega))

theorem prior_transfer (h : Prior n) (hi : 1 < i) (hk : 0 < k)
    (hz : 2*(k^u*i) ≤ z) (hp : k < p) (hn : p*z ≤ n) (hv : 3^v ≤ k^u) :
    Q 3 i^v ≤ Q p z^u := by
  have hx := Nat.mul_le_mul_right i hv
  have hh := Nat.le_mul_of_pos_left z (by omega : 0 < p)
  have ht := Nat.le_mul_of_pos_left i (Nat.pow_pos hk : 0 < k^u)
  have hw := prior_advance h hi (by decide : 0 < 1)
    (by rw [Nat.one_mul];omega : 3^v*(1*i)<n)
  rw [Nat.one_mul] at hw
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < i))
  exact hw.trans ((term_mono hx).trans (prior_cap_repeat h hi hk hz hp hn))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_cap_low
#print axioms A211384Rounding.LastFall.prior_cap_repeat
#print axioms A211384Rounding.LastFall.prior_transfer
