import A211384ABCRange

/-!
# The narrow range for multiplicity six

Apply abc at heights A and V with a smaller error. The estimates on
the two sides of H³ = X meet at that value for multiplicity five.
Failure of the stronger conclusion forces H near the cube root of X
and a large common radical between XY and UV.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 6000

theorem window {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L X) (hl : 5000*L 2 ≤ L X) :
    A < mass (A*B) (X*Y) 6 ^ 45 ∧
    (A < mass (A*B) (X*Y) 5 ^ 1000 ∨
      (X^32 < H^100 ∧ H^100 < X^35 ∧
       X^64 < radical (Nat.gcd (X*Y) ((Y*H+1)*(X*H+1))) ^ 100)) := by
  let U := Y*H+1
  let V := X*H+1
  have hU : U = Y*H+1 := rfl
  have hV : V = X*H+1 := rfl
  have hu : 0 < U := by omega
  have hv : 0 < V := by omega
  have hX : 0 < X := by omega
  have hH : 0 < H := by omega
  have hB : 0 < B := by rw [hb]; positivity
  have hA : X ≤ A := by rw [ha]; exact Nat.le_mul_of_pos_right _ hu
  have hXV : X ≤ V := (Nat.le_mul_of_pos_right _ hH).trans (Nat.le_succ _)
  have hxA := lmono hX hA
  have h₁ := log_radical_bound (1/1000) (by norm_num) (by norm_num) B 1 A
    hB (by decide) (by rw [ha,hb,hx]; ring) (by simp) (ht.trans hxA)
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/1000)*L A < L (radical (A*B)) at h₁
  have h₂ := log_radical_bound (1/1000) (by norm_num) (by norm_num) U H V
    hu hH (by rw [hU,hV,hx]; ring)
    (by rw [hU,Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left _)
    (ht.trans (lmono hX hXV))
  rw [mul_right_comm U H V] at h₂
  change (1-1/1000)*L V < L (radical (U*V*H)) at h₂
  have h₃ : (1-1/1000)*L A < gain A B X Y + 2*L X := by
    have hm := rad_le (Nat.mul_pos hX hy)
    rw [lmul hX hy] at hm
    unfold gain
    linarith only [h₁,hm,lmono hy (show Y ≤ X by omega)]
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
  have hvu : V ≤ U*2 := by
    rw [hV,hU,hx]
    have := Nat.le_mul_of_pos_left H hy
    nlinarith
  have hv' := lmono hv hvu
  rw [lmul hu (by decide)] at hv'
  have hx' : L A = L X + L U := by rw [ha,hU,lmul hX hu]
  have hp := lpos (by decide : 1 < (2:ℕ))
  constructor
  · have hbound := mass_estimate huv hxy hab 6
    norm_num at hbound
    by_contra! he
    have h₁₁ := lmono (pow_pos (mass_pos ..) 45) he
    rw [lpow] at h₁₁
    norm_num at h₁₁
    linarith only [h₁₁,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₂,hbound,hv',hx',hl,hp]
  by_cases hm : A < mass (A*B) (X*Y) 5 ^ 1000
  · exact Or.inl hm
  right
  have hbound := mass_estimate huv hxy hab 5
  norm_num at hbound
  have h₁₁ := lmono (pow_pos (mass_pos ..) 1000) (not_lt.mp hm)
  rw [lpow] at h₁₁
  norm_num at h₁₁
  have hlow : 32 * L X < 100 * L H := by
    linarith only [h₁₁,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₂,hbound,hv',hx',hl,hp]
  have hhigh : 100 * L H < 35 * L X := by
    linarith only [h₁₁,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₂,hbound,hv',hx',hl,hp]
  have hcommon : 64*L X < 100*(L (radical (U*V)) - gain A B X Y) := by
    linarith only [h₁₁,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₂,hbound,hv',hx',hl,hp]
  refine ⟨?_,?_,?_⟩
  · by_contra! he
    have hn := lmono (pow_pos hH 100) he
    rw [lpow,lpow] at hn
    norm_num at hn
    linarith only [hlow,hn]
  · by_contra! he
    have hn := lmono (pow_pos hX 35) he
    rw [lpow,lpow] at hn
    norm_num at hn
    linarith only [hhigh,hn]
  let g := Nat.gcd (X*Y) (U*V)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hxy
  have eq : radical g * radical (A*B) = radical (X*Y) * radical (U*V) := by
    rw [hab]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul _ _ id
  have h := congrArg L eq
  have ht' : 0 < A*B := by rw [hab]; exact Nat.mul_pos hxy huv
  rw [lmul (rad_pos hg) (rad_pos ht'),lmul (rad_pos hxy) (rad_pos huv)] at h
  by_contra! he
  have hn := lmono (pow_pos (rad_pos hg) 100) he
  rw [lpow,lpow] at hn
  norm_num at hn
  unfold gain at hcommon
  linarith only [h,hcommon,hn]

theorem improved_two {A B X Y : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hb : 0 < B) (ha : A = B+1) (hd : X*Y ∣ A*B) (hg : X^21 ≤ A^5)
    (ht : (heightThreshold (1/100) : ℝ) ≤ L A) :
    A < mass (A*B) (X*Y) 2 ^ 120 := by
  have hp : 0 < X := by omega
  have hm := mass_budget hb ha hd ht
  rw [lmul hp hy] at hm
  have hl := lmono (pow_pos hp 21) hg
  rw [lpow,lpow] at hl
  norm_num at hl
  by_contra! he
  have hk := lmono (pow_pos (mass_pos ..) 120) he
  rw [lpow] at hk
  norm_num at hk
  linarith only [hm,hl,hk,lmono hy (show Y ≤ X by omega),lpos (show 1 < A by omega)]

open Filter in
theorem eventual_window :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      X^2 < A →
      ∃ H : ℕ, 1 < H ∧ A = X*(Y*H+1) ∧ B = Y*(X*H+1) ∧
        A < mass (A*B) (X*Y) 6 ^ 45 ∧
        (A < mass (A*B) (X*Y) 5 ^ 1000 ∨
          (X^32 < H^100 ∧ H^100 < X^35 ∧
           X^64 < radical (Nat.gcd (X*Y) ((Y*H+1)*(X*H+1))) ^ 100)) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/1000) : ℝ)),
    h.eventually (eventually_ge_atTop (5000*L 2)),eventually_ge_atTop 3] with p ht hl hp3 hp hu
  intro X Y A B hs
  obtain ⟨H,hH,ha,hb⟩ := split_square hp hp3 hu
  have hx : X = Y+1 := OMA.A211384.prime_increment _ hp3 hp
  change A = X*(Y*H+1) at ha
  have hh : 1 < H := by
    by_contra! he
    rw [show H=1 by omega,mul_one,← hx,← sq] at ha
    exact hs.ne ha.symm
  have h₀ := lmono hp.pos (increasing.id_le p)
  exact ⟨H,hh,ha,hb,window hx (pos _ (by omega)) hh ha hb (le_trans ht h₀) (le_trans hl h₀)⟩

end A211384ABC
