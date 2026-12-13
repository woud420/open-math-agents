import A211384ABCTwo

/-!
# Multiplicity away from the earlier pair at the two ends of the range

If A is near the square or at least a fifth power of X, the exponent
two estimate can again avoid every prime of XY. For large H use A=B+1.
For small H use the other addition U+H=V and the divisor of H²−1.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 1600000

theorem large_term {A B X Y : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hb : 0 < B) (ha : A = B+1) (hd : X*Y ∣ A*B) (hg : X^5 ≤ A)
    (ht : (heightThreshold (1/100) : ℝ) ≤ L A) :
    A < mass (A*B) (X*Y) 2 ^ 12 := by
  have hp : 0 < X := by omega
  have hm := mass_budget hb ha hd ht
  rw [lmul hp hy] at hm
  have hl := lmono (pow_pos hp 5) hg
  rw [lpow] at hl
  norm_num at hl
  by_contra! he
  have hk := lmono (pow_pos (mass_pos ..) 12) he
  rw [lpow] at hk
  norm_num at hk
  linarith only [hm,hl,hk,lmono hy (show Y ≤ X by omega), lpos (show 1 < A by omega)]

theorem small_multiplier {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/100) : ℝ) ≤ L X) (hl : 110*L 2 ≤ L X) (hs : H^8 ≤ X) :
    A < mass (A*B) (X*Y) 2 ^ 25 := by
  let U := Y*H+1
  let V := X*H+1
  have hU : U = Y*H+1 := rfl
  have hV : V = X*H+1 := rfl
  have hu : 0 < U := by omega
  have hv : 0 < V := by omega
  have hX : 0 < X := by omega
  have hH : 0 < H := by omega
  have hA : X ≤ A := by rw [ha]; exact Nat.le_mul_of_pos_right _ hu
  have hXV : X ≤ V := (Nat.le_mul_of_pos_right _ hH).trans (Nat.le_succ _)
  have hxA := lmono hX hA
  have h₂ := log_radical_bound (1/100) (by norm_num) (by norm_num) U H V
    hu hH (by rw [hU,hV,hx]; ring)
    (by rw [hU,Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left _)
    (ht.trans (lmono hX hXV))
  rw [mul_right_comm U H V] at h₂
  change (1-1/100)*L V < L (radical (U*V*H)) at h₂
  have hab : A*B = X*Y*(U*V) := by rw [ha,hb,hU,hV]; ring
  have huv := Nat.mul_pos hu hv
  have hxy := Nat.mul_pos hX hy
  have h₄ : L A ≤ L X + L V := (geometry hx hy hh hU hV ha).1
  have h₅ := (geometry hx hy hh hU hV ha).2
  have h₆ : L V ≤ L A := by
    apply lmono hv
    rw [ha,hV]
    have hm := Nat.mul_le_mul_left H (show 1 ≤ Y from hy)
    rw [mul_one] at hm
    exact (Nat.add_le_add (Nat.mul_le_mul_left X (show H ≤ Y*H by rwa [mul_comm Y])) hX).trans
      (by rw [mul_add,mul_one])
  have h₇ := rad_mul huv hH
  have h₈ := rad_le hH
  have h₉ := compare_radicals hx hy hh hU hV ha hb
  have h₁₀ : L (U*V) = L A - L X + L V := by
    rw [lmul hu hv,ha,← hU,lmul hX hu]
    ring
  have hbound := mass_estimate huv hxy hab 2
  norm_num at hbound
  have hm := lmono (pow_pos hH 8) hs
  rw [lpow] at hm
  norm_num at hm
  by_contra! he
  have hlower := lmono (pow_pos (mass_pos ..) 25) he
  rw [lpow] at hlower
  norm_num at hlower
  linarith only [hlower,hm,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₂,hbound,hxA,hl,lpos (by decide : 1 < (2 : ℕ))]

open Filter in
theorem eventually_range :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      A = X^2 ∨ A < mass (A*B) (X*Y) 2 ^ 25 ∨
        (X^17 < (2*A)^8 ∧ A < X^5 ∧ A < mass (A*B) (X*Y) 6 ^ 100) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/100) : ℝ)),
    h.eventually (eventually_ge_atTop (110*L 2)),eventually_ge_atTop 5] with p ht hl hp5 hp hu
  intro X Y A B
  have hp3 : 3 ≤ p := by omega
  obtain ⟨H,hH,ha,hb⟩ := split_square hp hp3 hu
  have hx : X = Y+1 := OMA.A211384.prime_increment _ hp3 hp
  have hy : 0 < Y := pos _ (by omega)
  have hX : 0 < X := by omega
  have hB : 0 < B := pos _ (Nat.sub_pos_of_lt (show 1 < p^2 by nlinarith))
  have h₀ := lmono hp.pos (increasing.id_le p)
  have ht' : (heightThreshold (1/100) : ℝ) ≤ L X := le_trans ht h₀
  have hl' : 110*L 2 ≤ L X := le_trans hl h₀
  change A = X*(Y*H+1) at ha
  change B = Y*(X*H+1) at hb
  by_cases hh : H = 1
  · left
    rw [ha,hh,mul_one,← hx,sq]
  right
  have hh' : 1 < H := by omega
  by_cases hs : H^8 ≤ X
  · exact Or.inl (small_multiplier hx hy hh' ha hb ht' hl' hs)
  by_cases hg : X^5 ≤ A
  · have htA := lmono hX ((Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) X).trans hg)
    have hd : X*Y ∣ A*B := by rw [ha,hb]; exact Nat.mul_dvd_mul (dvd_mul_right ..) (dvd_mul_right ..)
    exact Or.inl ((large_term hx hy hB hu hd hg (ht'.trans htA)).trans_le
      (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  right
  refine ⟨?_,by omega,mass_six hx hy hh' ha hb ht' hl'⟩
  have hg' : X^2*H ≤ 2*A := by
    rw [ha,sq,mul_assoc,mul_left_comm 2 X]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  calc
    X^17 = (X^2)^8 * X := by ring
    _ < (X^2)^8 * H^8 := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ (2*A)^8 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hg' _

end A211384ABC
