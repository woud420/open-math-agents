import A211384AdjacentPack

/-!
# Rounding at a decreasing sequence of cofactors

For consecutive cofactors j+1,j, round x upwards to the next
multiple jt of j. The common multiple (j+1)jt lies at most
(j+1)(j−1) above (j+1)x. Continue with x replaced by (j+1)t.
As long as these common multiples remain below n we can sum
the reciprocal inequalities.
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

def reserve (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => reserve l r+(l+r+1)*(l+r-1)

theorem round_step {x j : ℕ} (hx : 0<x) (hj : 0<j) :
    ∃ y b, x<y ∧ 0<b ∧ j*y=b ∧
      b≤(j+1)*x+(j+1)*(j-1) ∧
      ∀ n, b<n → a x*a y≤a (n-1)*(a y-a x) := by
  let t := (x-1)/j+1
  have ht : 0<t := Nat.succ_pos _
  have h₀ := Nat.div_add_mod (x-1) j
  have h₁ := Nat.mod_lt (x-1) hj
  have h₂ : x≤j*t ∧ j*t≤x+(j-1) := by
    unfold t
    rw [mul_add,mul_one]
    omega
  have h₃ : j*t<(j+1)*t := Nat.mul_lt_mul_of_pos_right (by omega) ht
  refine ⟨(j+1)*t,(j+1)*(j*t),h₂.1.trans_lt h₃,by positivity,mul_left_comm ..,?_,?_⟩
  · rw [←mul_add];exact Nat.mul_le_mul_left _ h₂.2
  intro n hn
  have h₄ : (j+1)*t∣(j+1)*(j*t) := by rw [mul_left_comm];exact dvd_mul_left ..
  have h₅ := unit_width h₃ (by positivity) hn (dvd_mul_left ..) h₄
  simpa only [one_mul] using widen (r:=1) (pos _ (by positivity)) (pos _ (by positivity))
    (increasing.monotone h₂.1) le_rfl (by simpa only [one_mul] using h₅)

theorem round_width {n e l : ℕ} (hn : n-1=l*e) (hl : 0<l)
    (r : ℕ) {x : ℕ} (hx : 0<x) (fit : (l+r)*x+reserve l r<n) :
    x≤e ∧ r*a x*a e≤a (n-1)*(a e-a x) := by
  induction r generalizing x with
  | zero =>
    simp only [reserve,add_zero] at fit
    exact ⟨Nat.le_of_mul_le_mul_left (by omega : l*x≤l*e) hl,by simp⟩
  | succ r ih =>
    obtain ⟨y,b,h₀,h₁,h₂,h₃,h₄⟩ := round_step hx (by omega : 0<l+r)
    rw [reserve,←add_assoc l] at fit
    have h₅ : (l+r)*y+reserve l r<n := by omega
    obtain ⟨h₆,h₇⟩ := ih (hx.trans h₀) h₅
    have h₈ := h₄ n (by omega)
    refine ⟨h₀.le.trans h₆,?_⟩
    rw [add_comm r]
    exact add_width (pos _ (hx.trans h₀)) (increasing h₀).le (increasing.monotone h₆)
      (by rwa [one_mul]) h₇

theorem round_gap {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q)
    (h : reserve l (k-l-1)<p) : V+(k-l)≤U := by
  have h₀ : l<k := by
    by_contra! h'
    have := Nat.mul_le_mul h' hpq.le
    have := hu.1
    omega
  have h₁ : 0<l := Nat.pos_of_mul_pos_right (by rw [←hn'];have := hu.1;omega)
  have h₂ : (l+(k-l-1))*p+reserve l (k-l-1)<n := by
    rw [show l+(k-l-1)=k-1 by omega,Nat.sub_mul,one_mul,←hn]
    have := Nat.le_mul_of_pos_left p (show 0<k by omega)
    omega
  have := quotient_gap hp hpq hu ha hb (round_width hn' h₁ _ hp h₂).2
  omega

#print axioms round_step
#print axioms round_width
#print axioms round_gap
end A211384Adjacent
