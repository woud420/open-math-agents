import A211384SuperTriplePlateauDilation

/-!
# Stronger losses for deficient growth at the smaller argument
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


variable {N K b B u v w s T : ℕ}
open PairWindow

theorem cancel_loss (hv : 0 < v)
    (ht : T^(2*k) < u)
    (h : s^k*u ≤ v^k) :
    u*(s*T)^(2*k) < v^(2*k) := by
  apply Nat.lt_of_mul_lt_mul_right (a := u)
  calc
    _ = (s^k*u)^2 * T^(2*k) := by rw [mul_pow s T, mul_pow (s^k), ←pow_mul,mul_comm k 2]; ring
    _ ≤ (v^k)^2 * T^(2*k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ < (v^k)^2 * u := Nat.mul_lt_mul_of_pos_left ht (pow_pos (pow_pos hv _) _)
    _ = _ := by rw [←pow_mul,mul_comm k 2]

theorem cancel_scale (ht : 0 < T) (hw : 0 < w)
    (he : s*v = T*w) (ha : u*s^k < w^k) : u*T^k < v^k := by
  apply Nat.lt_of_mul_lt_mul_right (a := w^k)
  rw [mul_assoc, ←mul_pow,←he,mul_pow,←mul_assoc,mul_comm (v^k)]
  exact Nat.mul_lt_mul_of_pos_right ha (pow_pos (by
    have := Nat.mul_pos ht hw
    rw [←he] at this
    exact Nat.pos_of_mul_pos_left this) _)

theorem loss_gcd (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (h : a y*(a (p*q*d)*a d)^(2*k) < (a (p*d)*a (q*d))^(2*k)) :
    a y * top p q d ^ (2*k) < common p q d ^ (2*k) ∧
    a y * Q p (q*d) ^ (2*k) < Q p d ^ (2*k) := by
  have hw := Nat.mul_pos (apos (Nat.mul_pos hp hd)) (apos (Nat.mul_pos hq hd))
  have hv := apos (Nat.mul_pos hp (Nat.mul_pos hq hd))
  rw [←mul_Q] at hv
  have ht := Nat.pos_of_mul_pos_right hv
  refine ⟨cancel_scale (Nat.gcd_pos_of_pos_left _ ht) hw (gcd_identity ..) h,?_⟩
  refine cancel_scale ht hw ?_ h
  rw [mul_assoc,mul_comm (a d),mul_Q,mul_left_comm (Q p (q*d)),mul_Q,mul_assoc p,mul_comm]

theorem deficient (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hy : y ≤ p*d) (hx : x ≤ q*d) (hn : p*q*d ≤ N)
    (ht : a d^(2*k) < a y)
    (h : a N^k*a y ≤ (a x * a y)^k) :
    a y * top p q d ^ (2*k) < common p q d ^ (2*k) ∧
    a y * Q p (q*d) ^ (2*k) < Q p d ^ (2*k) := by
  apply loss_gcd hp hq hd
  have hv := Nat.mul_pos (apos (Nat.mul_pos hp hd)) (apos (Nat.mul_pos hq hd))
  apply cancel_loss hv ht
  refine ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (increasing.monotone hn) _)).trans h).trans ?_
  rw [mul_comm (a x)]
  exact Nat.pow_le_pow_left
    (Nat.mul_le_mul (increasing.monotone hy) (increasing.monotone hx)) _

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.deficient
