import A211384SuperTriplePlateauAmplify

/-!
# A uniform bound at arbitrarily many scales

Every three steps of ratio floor(8p/5) gain an extra factor of three
in their argument. Growth on this extra interval pays all constants.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


open PairWindow
variable {K R B L s c : ℕ}

theorem unit_cost
    (ht : (4*B*C)^j * x < a y)
    (hu : a y ≤ (4*B*L)^j * a s) :
    C^j * x < L^j * a s := by
  apply Nat.lt_of_mul_lt_mul_left (a := (4*B)^j)
  simpa only [mul_pow,mul_assoc] using ht.trans_le hu

theorem geometric_steps (hc : 0 < C) (hb : 0 < B) :
    ∃ R : ℕ, 0 < R ∧ ∀ p x L : ℕ, R ≤ p → R ≤ x → C ≤ L →
      (∀ j s : ℕ, 0 < s →
        a (min (4*x) (21*(s*(8*p/5)^j))) ≤ (4*B*L)^j * a (21*s)) →
      ∀ j : ℕ, 0 < j → C^j * a (min x (21*p^j)) < L^j := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (above_two ((4*B*C)^3 * a 63) 3 1 (by decide) (by decide))
  refine ⟨M+20,by omega,?_⟩
  intro p x L hp hx hl hh j
  have ht : 3*p^3 ≤ (8*p/5)^3 := by
    have hv := Nat.pow_le_pow_left (by omega : 3*p ≤ 2*(8*p/5)) 3
    nlinarith only [hv,Nat.zero_le (p^3)]
  have hp₀ : p ≤ 8*p/5 := by omega
  have hv : 0 < 4*B*C := by positivity
  have hv₁ : 0 < a 63 := apos (by decide)
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    let t := min x (21*p^j)
    have hm : M ≤ t := le_min (by omega)
      ((show M ≤ p by omega).trans ((Nat.le_self_pow hj.ne' _).trans (by omega)))
    have hx' : t ≤ x := min_le_left ..
    have hp' : t ≤ 21*p^j := min_le_right ..
    by_cases hj' : j ≤ 3
    · let y := min (4*x) (21*(3*(8*p/5)^j))
      have hy : 3*t ≤ y := le_min (by omega)
        (by nlinarith only [hp',Nat.pow_le_pow_left hp₀ j])
      have ha := hM t hm y (by omega)
      have hu := hh j 3 (by decide)
      have hz : (4*B*C)^j * (a t * a 63) < a y := by
        rw [mul_comm (a t), ←mul_assoc]
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right hv hj'))).trans_lt ha
      apply Nat.lt_of_mul_lt_mul_right (a := a 63)
      rw [mul_assoc]
      exact unit_cost hz hu
    obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
    have hi := ih k (by omega) (by omega)
    by_cases hxk : x ≤ 21*p^k
    · rw [min_eq_left hxk] at hi
      have hxj : x ≤ 21*p^(k+3) := hxk.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [min_eq_left hxj,pow_add,pow_add L,mul_right_comm]
      exact Nat.mul_lt_mul_of_lt_of_le hi (Nat.pow_le_pow_left hl _) (pow_pos (hc.trans_le hl) _)
    rw [min_eq_right (by omega : 21*p^k ≤ x)] at hi
    let y := min (4*x) (21*(p^k*(8*p/5)^3))
    have hy : 3*t ≤ y := by
      apply le_min (by omega)
      rw [pow_add] at hp'
      nlinarith only [hp',Nat.mul_le_mul_left (p^k) ht]
    have ha := hM t hm y (by omega)
    have hz : (4*B*C)^3 * a t < a y := by
      exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hv₁)).trans_lt ha
    have hu := hh 3 (p^k) (pow_pos (by omega) _)
    have he := unit_cost hz hu
    calc
      _ = C^k * (C^3 * a t) := by rw [pow_add, mul_assoc]
      _ < C^k * (L^3 * a (21*p^k)) := Nat.mul_lt_mul_of_pos_left he (pow_pos hc _)
      _ = L^3 * (C^k * a (21*p^k)) := by ring
      _ ≤ L^3 * L^k := Nat.mul_le_mul_left _ hi.le
      _ = _ := by rw [pow_add,mul_comm]

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.geometric_steps
