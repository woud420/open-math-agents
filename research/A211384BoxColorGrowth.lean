import A211384BoxColorCount

/-!
# A lower bound of order log n log log n for log a(n)

On the subsequence nᵢ = 2^(2^i−2) the shifted square gain gives
a(nᵢ₊₁) > 2^d a(nᵢ)² unless a(nᵢ₊₁) already exceeds d^d, where
d=floor((2^i−1)/20000). Either alternative suffices for induction.
-/

namespace A211384Color
open Filter SuperGrowth OMA.S_oeis_a211384
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 300000

def tower (i : ℕ) := 2^(2^i-2)

private theorem step {t i : ℕ} (ht : 17 ≤ t) (hi : t ≤ i)
    (hg : ∀ d : ℕ, d=(2^i-1)/20000 →
      d^d < a (2^(2^i-1)) ∨
        2^d*a (2^(2^i-1)/2)^2 < a ((2^(2^i-1))^2))
    (h : 2^((i-t)*2^i) ≤ a (tower i)^65536) :
    2^((i+1-t)*2^(i+1)) ≤ a (tower (i+1))^65536 := by
  let d := (2^i-1)/20000
  have hm : 0 < (2:ℕ)^(i-15) := by positivity
  have he : 2^i = 2^(i-15)*32768 := by
    rw [show 32768=(2:ℕ)^15 by norm_num,←pow_add,Nat.sub_add_cancel (by omega)]
  have hd : 2^(i-15) ≤ d := by
    unfold d
    rw [Nat.le_div_iff_mul_le (by decide)]
    omega
  have hh : 2^(i+1) ≤ d*65536 := by
    rw [pow_succ]
    omega
  have h₀ : 2 ≤ (2:ℕ)^i := (Nat.le_self_pow (by omega : i≠0) _)
  have h₁ : (2^(2^i-1))^2 = tower (i+1) := by
    unfold tower
    rw [←pow_mul,pow_succ 2 i,show (2^i-1)*2=2^i*2-2 by omega]
  rcases hg d rfl with hg|hg
  · have h₂ : 2^(i+1-t) ≤ d := (Nat.pow_le_pow_right (by decide) (by omega)).trans hd
    have h₃ := Nat.pow_le_pow_left h₂ d
    have h₄ := (h₃.trans hg.le).trans (increasing.monotone
      (show 2^(2^i-1) ≤ tower (i+1) by rw [←h₁];exact Nat.le_self_pow (by decide) _))
    apply le_trans _ (Nat.pow_le_pow_left h₄ 65536)
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hh)
  have h₂ : 2^(2^i-1)/2=tower i := by
    unfold tower
    rw [show 2^i-1=2^i-2+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide)]
  rw [h₂,h₁] at hg
  apply le_trans _ (Nat.pow_le_pow_left hg.le 65536)
  rw [mul_pow,←pow_mul 2 d,←pow_mul (a _),mul_comm 2 (65536:ℕ),pow_mul (a _)]
  have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hh)
    (Nat.pow_le_pow_left h 2)
  apply le_trans _ h₃
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show i+1-t=i-t+1 by omega,add_mul,one_mul,pow_succ 2 i]
  exact le_of_eq (by ring)

theorem tower_lower :
    ∃ t : ℕ, 17 ≤ t ∧ ∀ i : ℕ, t ≤ i →
      2^((i-t)*2^i) ≤ a (tower i)^65536 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp gain
  let t := N+17
  have ht : 17 ≤ t := by unfold t;omega
  refine ⟨t,ht,?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,zero_mul,pow_zero]
    exact Nat.one_le_pow _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (increasing (by unfold tower;positivity : 0 < tower t)))
  | succ i hi ih =>
    have h₀ := Nat.lt_two_pow_self (n:=i)
    exact step ht hi (hN (2^i-1) (by unfold t at hi;omega)) ih

theorem growth :
    ∀ᶠ n : ℕ in atTop, (Nat.log 2 n)^(Nat.log 2 n) ≤ a n^262144 := by
  obtain ⟨t,ht,h⟩ := tower_lower
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(2^(2*t+1)))] with n hn
  let x := Nat.log 2 n
  let i := Nat.log 2 x
  have hn₀ : 0<n := (pow_pos (by decide : (0:ℕ)<2) _).trans_le hn
  have hx : 2^(2*t+1) ≤ x := by
    exact (Nat.le_log_iff_pow_le (by decide : 1<(2:ℕ)) hn₀.ne').mpr hn
  have hx₀ : 0<x := (pow_pos (by decide : (0:ℕ)<2) _).trans_le hx
  have hi : 2*t+1 ≤ i := (Nat.le_log_iff_pow_le (by decide) hx₀.ne').mpr hx
  have hu : x ≤ 2^(i+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hi₀ : tower i ≤ n := by
    unfold tower
    apply le_trans _ (Nat.pow_log_le_self 2 hn₀.ne')
    exact Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans (Nat.pow_log_le_self 2 hx₀.ne'))
  have he : (i+1)*x ≤ ((i-t)*2^i)*4 := by
    apply (Nat.mul_le_mul (by omega : i+1 ≤ 2*(i-t)) hu).trans
    rw [pow_succ 2 i]
    exact le_of_eq (by ring)
  change x^x ≤ a n^262144
  apply (Nat.pow_le_pow_left hu _).trans
  rw [←pow_mul]
  apply (Nat.pow_le_pow_right (by decide) he).trans
  rw [pow_mul,show 262144=65536*4 by decide,pow_mul (a _)]
  exact Nat.pow_le_pow_left ((h i (by omega)).trans (Nat.pow_le_pow_left
    (increasing.monotone hi₀) _)) _

end A211384Color

#print axioms A211384Color.growth
