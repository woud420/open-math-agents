import A211384Track22OffsetLSixPack

/-!
# The five halves estimate for the next four least primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_six_bound (h : Prior n) (hp : 53≤p) (hq : p≤67) (hz : 10000≤z)
    (ht : 2*(p*z)+100≤t) (hn : 2*(p*t)<n)
    (hg : Q 2 z≤b) (hi : Q 2 (p*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (p*t)≤b) :
    Q p z^5≤b^26*Q p t^2 := by
  have hs := Nat.mul_le_mul_right z hp
  have hr := Nat.mul_le_mul_right t hp
  have ha := h.off_six_last hp hq hz ht (by omega) hg hi hj
  have hb := h.off_six_pack (by omega : 10000≤t) (by omega) hj
  have hc := Nat.mul_le_mul_right (a (p*t)) hk
  rw [quot] at hc
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega)) hc))
  have he := Nat.pow_le_pow_left hd 2
  have hf := Nat.pow_le_pow_left ha 5
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 2 5,Nat.pow_mul (Q 3 _)] at hf
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<t)) (n:=2))
  rw [Nat.mul_assoc (b^26),←Nat.mul_pow,quot]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hf)
  rw [Nat.mul_assoc,←Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [←Nat.mul_assoc (b^2),←Nat.pow_succ,Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]

end A211384Rounding
#print axioms A211384Rounding.Prior.off_six_bound
