import A211384Dual18Weights
import A211384Edge18Supply

/-!
# A forced run at quotient four on a semiprime deletion
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem weight_bound (hx : 3≤x) (hk : k ∣ weight x) :
    k * M x ≤ a x ∧ k * a x ≤ k * a (x-1) + a x := by
  have h₁ := Nat.mul_le_mul_left (M x) (Nat.le_of_dvd (weight_pos hx) hk)
  rw [weight_eq hx, mul_comm] at h₁
  have h₂ := Nat.mul_le_mul_left k (greedy x hx)
  rw [Nat.mul_sub] at h₂
  exact ⟨h₁,by omega⟩

theorem prior_cap (hx : 3≤x) (hk : k ∣ weight x) (hk' : 0<k) (hu : mult 2 x=m)
    (hn : m*k ≤ n*(k-1)) : mult 2 (x-1)<n := by
  have h₀ := increasing (show 2*(x-1)<2*x by omega)
  rw [mult_eq,mult_eq 2 x,hu] at h₀
  have h₁ := (weight_bound hx hk).2
  by_contra! hb
  have h₂ := Nat.mul_le_mul_right (a (x-1)) hb
  have h₃ := Nat.mul_le_mul_right (a x) hn
  have h₄ := Nat.mul_le_mul_left n (show (k-1)*a x≤k*a (x-1) by
    rw [Nat.sub_mul,one_mul]
    omega)
  have h₅ := Nat.mul_lt_mul_of_pos_left (h₂.trans_lt h₀) hk'
  rw [←mul_assoc,←mul_assoc,mul_comm k n,mul_comm k m] at h₅
  rw [←mul_assoc,←mul_assoc] at h₄
  omega

structure Previous (x y v : ℕ) : Prop where
  wx : 15 ∣ weight x
  wy : 9 ∣ weight y
  wv : 6 ∣ weight v
  qx : mult 2 (x-1)=4
  qy : 4≤ mult 2 (y-1) ∧ mult 2 (y-1)≤5
  qv : 4≤ mult 2 (v-1) ∧ mult 2 (v-1)≤7

theorem Ladder.previous (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r)
    (hf : A211384Jump17.Failure 2 8 4 (p*q*r)) : Previous (q*r) (p*r) (p*q) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.weights hp hq hr hp' hq' hr'
  have h₃ := Nat.mul_le_mul hq' hr'
  have h₄ := Nat.mul_le_mul hp' hr'
  have h₅ := Nat.mul_le_mul hp' hq'
  have h₆ := prior_cap (by omega) h₀ (by decide) h.qx (n:=5) (by decide)
  have h₇ := prior_cap (by omega) h₁ (by decide) h.qy (n:=6) (by decide)
  have h₈ := prior_cap (by omega) h₂ (by decide) h.qv (n:=8) (by decide)
  have h₉ := hf.prior (q*r-1) (by omega) (by
    have := Nat.le_mul_of_pos_left (q*r) hp.pos;rw [mul_assoc];omega)
  have h₁₀ := hf.prior (p*r-1) (by omega) (by
    have := Nat.le_mul_of_pos_right (p*r) hq.pos;rw [mul_right_comm];omega)
  have h₁₁ := hf.prior (p*q-1) (by omega) (by
    have := Nat.le_mul_of_pos_right (p*q) hr.pos;omega)
  exact ⟨h₀,h₁,h₂,by omega,⟨h₁₀,by omega⟩,h₁₁,by omega⟩

theorem Previous.half (h : Previous x y v) (hx : 401≤x) (ho : ¬2∣x) :
    6≤ mult 2 ((x-1)/2) := by
  have h₁ := A211384Edge18.fourth (m:=(x-1)/2) (by omega)
  rw [show 4*((x-1)/2)=2*(x-1) by omega,mult_eq 2 (x-1),h.qx] at h₁
  have h₂ := mult_eq 2 ((x-1)/2)
  rw [show 2*((x-1)/2)=x-1 by omega] at h₂
  exact Nat.lt_of_mul_lt_mul_right (show 5*a ((x-1)/2)< mult 2 ((x-1)/2)*a ((x-1)/2)
    by omega)

end A211384Dual18
#print axioms A211384Dual18.Ladder.previous
#print axioms A211384Dual18.Previous.half
