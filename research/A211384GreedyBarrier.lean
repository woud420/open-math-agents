import A211384GreedySpacing

/-!
# Greedy lower bounds until the first composite unit step
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def reserve (j : ℕ) := if j.Prime then 1 else 2

def barrier (i : ℕ) : ℕ → ℕ
  | 0 => a i
  | t+1 =>
    let j := i+t+1
    ((barrier i t + (reserve j-1))/M j+1)*M j

theorem reserve_le {i n : ℕ} (hi : 26≤ i) (hl : i < n) (hmin : ¬Earlier n) :
    a (i-1)+reserve i ≤ a i := by
  have := increasing (show i-1 < i by omega)
  unfold reserve
  split
  · omega
  next hc =>
    by_contra! h
    exact hmin ⟨i,hl,by omega,hc,by omega,by omega,by omega⟩

theorem round_ge {v u b : ℕ} (hv : 0<v) (hb : b∣v) (hl : u<v) :
    (u/b+1)*b≤v := by
  have h := Nat.pos_of_dvd_of_pos hb hv
  obtain ⟨k,hk⟩ := hb
  rw [hk,mul_comm] at hl
  have h' : u/b<k := (Nat.div_lt_iff_lt_mul h).mpr hl
  rw [hk,mul_comm b k]
  exact Nat.mul_le_mul_right _ h'

theorem barrier_le {i n : ℕ} (hi : 26≤ i) (hmin : ¬Earlier n) (t : ℕ)
    (hl : i+t < n) : barrier i t≤a (i+t) := by
  induction t with
  | zero => simp [barrier]
  | succ t ih =>
    rw [barrier,←Nat.add_assoc i t 1]
    apply round_ge (pos _ (by omega)) (modulus_dvd (by omega))
    have hr := reserve_le (i:=i+t+1) (by omega) hl hmin
    rw [Nat.add_sub_cancel] at hr
    have hs : 0<reserve (i+t+1) := by unfold reserve;split <;> omega
    have := ih (by omega)
    omega

theorem barrier_descent {i n x : ℕ} (hi : 26≤ i) (hl : i < n) (hu : Bad n)
    (hx : meets n x) (hs : x ≤ barrier i (n-1-i))
    (hb : a i + cost i (n-1-i) + 1 < x+M n*M (n-1)) :
    Earlier n := by
  by_contra hmin
  have h₀ := barrier_le hi hmin (n-1-i) (by omega)
  rw [show i+(n-1-i)=n-1 by omega] at h₀
  have h₁ := hu.2.2.2.2
  have h₂ := separation (unit_coprime (by omega) hu) hx (meeting (by omega) hu) (by omega)
  have := greedy_ceiling (by omega : 2≤ i) hl hu
  omega

#print axioms barrier_le
#print axioms barrier_descent
end A211384Greedy
