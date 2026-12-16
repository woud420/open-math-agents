import A211384SuperTripleWalkCyclotomic
import A211384SuperTriplePlateauLayer

/-!
# Transferring growth from a prime power to a slightly larger scale
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Walk
variable {n k u v i D : ℕ}

theorem dilate (hn : 0<n) (m : ℕ) : m * a n ≤ a (m*n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hn)
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hl)
      (Nat.dvd_sub (term_dvd (dvd_mul_left n (m+1))) (term_dvd (dvd_mul_left n m)))
    rw [Nat.succ_mul]
    exact (Nat.add_le_add ih hh).trans_eq (Nat.add_sub_of_le hl.le)

theorem prime_width (hp : t.Prime) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    a (t^k) ≤ a (t^k-1) + a (t^(k-1)) ∧ a (t^k) ≤ 2 * a (t^k-1) := by
  have hn := ht.trans (Nat.le_self_pow (by omega : k≠0) t)
  have hm : M (t^k) = a (t^(k-1)) := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro d hd
      obtain ⟨j,hj,rfl⟩ := (Nat.mem_properDivisors_prime_pow hp _).mp hd
      exact term_dvd (pow_dvd_pow _ (by omega : j≤k-1))
    exact Finset.dvd_lcm (f:=a) ((Nat.mem_properDivisors_prime_pow hp k).mpr
      ⟨k-1,by omega,rfl⟩)
  have hr : a (t^k) = (a (t^k-1)/M (t^k)+1)*M (t^k) := recurrence _ hn
  rw [hm,add_mul,one_mul] at hr
  have hh := Nat.div_mul_le_self (a (t^k-1)) (a (t^(k-1)))
  have hd := dilate (pow_pos hp.pos (k-1)) t
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)] at hd
  have := Nat.mul_le_mul_right (a (t^(k-1))) ht
  omega

theorem pullback : Plateau.Pullback := by
  intro k hk
  filter_upwards [eventually_ge_atTop (2^k.totient),eventually_ge_atTop 3] with t hs ht hp
  let H := t^(k+k.totient+2)
  let A := a (t^k)
  let X := a (t^(k-1))
  let Y := a (t^(k+k.totient+3))
  let m := k.divisors.card+1
  have hn := ht.trans (Nat.le_self_pow (by omega : k≠0) t)
  have h := (route_power (show 1<t by omega) (by omega : 0<k) hs).adjacent
    (by omega) hn
  have hh : 2 * a H ≤ Y := by
    have ha := (Nat.mul_le_mul_right (a H) (show 2≤t by omega)).trans
      (dilate (pow_pos hp.pos _) t)
    unfold H at ha
    rw [←pow_succ'] at ha
    exact ha
  have he := prime_width hp ht hk
  have hb : A * A^m ≤ X * Y^m := by
    calc
      _ ≤ A * (2*a (t^k-1))^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he.2 m)
      _ = 2^m * (a (t^k) * a (t^k-1)^m) := by rw [mul_pow]; unfold A; ring
      _ ≤ 2^m * (X * a H^m) := Nat.mul_le_mul_left _
        (h.1.trans (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add'.mpr he.1)))
      _ = X * (2*a H)^m := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m)
  have hu : A ≤ Y := increasing.monotone (Nat.pow_le_pow_right hp.pos (by omega))
  have hm : m ≤ k+2 := (Nat.add_le_add_right (Nat.card_divisors_le_self k) 1).trans (by omega)
  have hx := Nat.mul_le_mul hb (Nat.pow_le_pow_left hu (k+2-m))
  rw [mul_assoc A,←pow_add,Nat.add_sub_of_le hm,mul_assoc X,←pow_add,Nat.add_sub_of_le hm,
    ←pow_succ'] at hx
  exact hx

end Walk

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Walk.prime_width
#print axioms SuperGrowth.Triple.Walk.pullback
