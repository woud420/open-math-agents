import A211384SuperTriplePlateauGeometric

/-!
# A uniform bound for recovered rows at all large drops

For every fixed factor C and each positive integer j (allowed to
grow with n), the j-th power of the recovered row exceeds C^j times
the term at min(n/p, 21p^j). This holds unless there is an array
of simultaneous large losses strictly between 1.7n and 1.91n.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


open PairWindow
variable {B K : ℕ}

theorem large_row (hK : 0<K) (hB : 0<B) (hC : 0<C) :
    ∃ P : ℕ, 0<P ∧ ∀ᶠ n : ℕ in atTop, ∀ p, P ≤ p → Nat.Prime p → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → ¬DenseLoss n p K B →
      ∀ j : ℕ, 0 < j → C^j * a (min (n/p) (21*p^j)) < row n p ^ j := by
  obtain ⟨R,hR,hs⟩ := amplify hK
  obtain ⟨M,hM⟩ := eventually_atTop.mp hs
  obtain ⟨S,hS,hg⟩ := geometric_steps hC hB
  let T := R+M+S+C+1
  refine ⟨T,by unfold T;omega,?_⟩
  filter_upwards [every_row 1,eventually_ge_atTop 3,
    eventually_gt_atTop ((4*C*a T)*a T)] with n hr hn ht
  intro p hp₀ hp hd hv hw he j hj
  have hx := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have h₀ := hr p hp hd hv hw
  rw [pow_one] at h₀
  by_cases hu : T ≤ n/p ∧ T ≤ p
  · have hm : M ≤ p := by unfold T at hu;omega
    have hs' : S ≤ p := by unfold T at hu;omega
    have hr' : R ≤ n/p := by unfold T at hu;omega
    have ht' : S ≤ n/p := by unfold T at hu;omega
    have hc : C ≤ row n p := by unfold T at hu;omega
    exact hg p (n/p) _ hs' ht' hc (hM p hm n hp hd hn hv hw hr' B hB he) j hj
  have hh : n/p < T := by omega
  · have hi := (ht.trans_le ((show n ≤ 2*n by omega).trans (increasing.id_le _))).trans_le
      (two_m hn hv hw)
    rw [←(PairWindow.split hn hp hd).1] at hi
    have hu₀ : C*a T < row n p := by
      apply Nat.lt_of_mul_lt_mul_right (a := a T)
      apply Nat.lt_of_mul_lt_mul_left (a := 4)
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (row n p)
        (increasing.monotone hh.le)))
      convert hi using 1
      ring
    have hu₁ := Nat.pow_lt_pow_left hu₀ hj.ne'
    rw [mul_pow] at hu₁
    exact (Nat.mul_le_mul_left _ ((increasing.monotone
      ((min_le_left ..).trans hh.le)).trans (Nat.le_self_pow hj.ne' _))).trans_lt hu₁

theorem relative_row (hK : 0<K) (hB : 0<B) (hC : 0<C) :
    ∃ P : ℕ, 0<P ∧ ∀ᶠ n : ℕ in atTop, ∀ p, P ≤ p → Nat.Prime p → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → ¬DenseLoss n p K B →
      ∀ j : ℕ, 0 < j → n ≤ 21*p^(j+1) →
        C^j * a (2*n) < row n p ^ (j+1) := by
  obtain ⟨P,hP,hs⟩ := large_row hK hB (by positivity : 0 < 4*C)
  refine ⟨P,hP,?_⟩
  filter_upwards [hs,eventually_ge_atTop 3,every_row 1] with n h hn hr
  intro p hp₀ hp hd hv hw he j hj hj'
  have h₀ := h p hp₀ hp hd hv hw he j hj
  have hm : n/p ≤ 21*p^j := by
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [Nat.div_mul_cancel hd, mul_assoc, ←pow_succ]
    exact hj'
  rw [min_eq_left hm,mul_pow] at h₀
  have hl := two_m hn hv hw
  rw [←(PairWindow.split hn hp hd).1] at hl
  have hh := (pow_pos hp.pos 1).trans (hr p hp hd hv hw)
  calc
    _ ≤ C^j * (4*(row n p*a (n/p))) := Nat.mul_le_mul_left _ hl
    _ ≤ C^j * (4^j*(row n p*a (n/p))) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_self_pow hj.ne' _))
    _ = 4^j * C^j * a (n/p) * row n p := by ring
    _ < row n p ^ j * row n p := Nat.mul_lt_mul_of_pos_right h₀ hh
    _ = _ := by rw [pow_succ]

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.large_row
#print axioms SuperGrowth.Triple.Plateau.relative_row
