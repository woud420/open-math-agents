import A211384Jump17Before

/-!
# A simultaneous upper comparison at two near-doubles

If the same two short intervals are both quiet, the loss also occurs
at index 2n-2pq. To avoid a loss at 2n-pq there must be a reset at 2r-1.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C : ℕ}

set_option maxHeartbeats 30000000 in
theorem pair_floor (he : ¬Decrease N) (hn : 7600≤n) (hl : 2*n<N) :
    2^32 ≤ mult 2 n := by
  by_cases hu : n≤12000
  · have h : (2^32-1)*a n < a (2*n) := sampleCover_sound (δ:=0)
      (xs:=[8267,8645,11213,12000]) (by decide +kernel) hn hu
    rw [mult_eq] at h
    have := Nat.lt_of_mul_lt_mul_right h
    omega
  exact (by decide : (2:ℕ)^32≤2^36).trans (A211384GrowthTriple.high_double he (by omega) hl)

theorem after (hp : 0<p) (hq : 0<q) (hr : 1<r)
    (hv : mult 2 (p*q*r)=2) (ha : 0<u) (hu : u<2*r)
    (h : (2*C)*(a u*(a (p*r)*a (q*r))) ≤ a r*(a (p*u)*a (q*u))) :
    Smaller p q r p q u C := by
  have hh := increasing (Nat.mul_lt_mul_of_pos_left hu (Nat.mul_pos hp hq))
  rw [mul_left_comm, mult_eq 2, hv] at hh
  have h₁ := Nat.mul_lt_mul_of_pos_right hh
    (Nat.mul_pos (singles_pos hp hq hr.bot_lt) (pairs_pos hp hq ha))
  unfold Smaller amount singles pairs at *
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  calc
    _ = a (p*q*u)*(a p*a q)*a (p*q)*(2*C*(a u*(a (p*r)*a (q*r)))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = a (p*q*u)*(a p*a q*a r*(a (p*q)*a (p*u)*a (q*u))) := by ring
    _ < _ := h₁
    _ = _ := by ring

theorem shifted (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hro : q<r)
    (hqo : ¬2∣q) (hr' : 97≤r) (h₀ : p<r)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r)))
    (hb : ¬Burst p r) (hc : ¬Burst q r) (hu : 2*(r-1)≤u) (hu' : u<2*r)
    (ha : a u ≤ k*a (2*(r-1))) (hk : 2*C*k*9363^2≤2^32) :
    Smaller p q r p q u C := by
  have h₁ := no_burst hp hr h₀.ne hq (by rwa [mul_right_comm]) (by rwa [mul_right_comm]) hb
  have h₂ := no_burst hq hr hro.ne hp (by rwa [mul_right_comm,mul_comm q p])
      (by rwa [mul_right_comm,mul_comm q p]) hc
  have h₃ : 7600≤p*(r-1) := by
    have h₄ := all_pair_size hp hr hq h₀ (by rwa [mul_right_comm]) (by rwa [mul_right_comm])
    have h₅ := Nat.mul_le_mul_left p (show 96*r≤97*(r-1) by omega)
    rw [mul_left_comm p 96, mul_left_comm p 97] at h₅
    nlinarith only [h₄,h₅]
  have h₄ : 2*(p*(r-1)) < 2*(p*q*r) := by
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    exact (Nat.mul_lt_mul_of_pos_left (by omega : r-1 < r) hp.pos).trans_le
      (Nat.mul_le_mul_right r (Nat.le_mul_of_pos_right _ hq.pos))
  have h₅ := Nat.mul_le_mul_right (a (p*(r-1))) (pair_floor he h₃ h₄)
  rw [←mult_eq, mul_left_comm 2 p] at h₅
  have h₆ : 2*q*(r-1)<2*(p*q*r) := by
    rw [mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_lt_mul_of_pos_left (by omega : r-1<r) hq.pos).trans_le
      (Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left _ hp.pos))) (by decide)
  have h₇ := super he (by decide : 0<2) hq.pos (by omega : 1<r-1) (.inr hqo) h₆
  rw [mul_comm 2 q,mul_assoc q] at h₇
  have h₈ := h₅.trans (increasing.monotone (Nat.mul_le_mul_left p hu))
  have h₉ := h₇.trans (Nat.mul_le_mul (increasing.monotone (Nat.mul_le_mul_left q hu))
    (increasing.monotone (by omega : r-1≤r)))
  apply after hp.pos hq.pos hr.one_lt hv (by omega) hu'
  calc
    _ ≤ 2*C*(k*a (2*(r-1))*(9363*a (p*(r-1))*(9363*a (q*(r-1))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.mul_le_mul h₁ h₂))
    _ = 2*C*k*9363^2*a (p*(r-1))*(a (2*(r-1))*a (q*(r-1))) := by ring
    _ ≤ _ := Nat.mul_le_mul ((Nat.mul_le_mul_right _ hk).trans h₈) h₉
    _ = _ := by ring

end A211384Jump17
#print axioms A211384Jump17.pair_floor
#print axioms A211384Jump17.after
#print axioms A211384Jump17.shifted
