import A211384ABCResidual

/-!
# A tighter version of the multiplicity-five estimate

A smaller effective abc parameter sharpens both the exponent comparison
and the modulus. This version is used for a small half-index quotient.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 30000000

theorem critical_tight {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/20000000) : ℝ) ≤ L X) (hl : 50000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000000) :
    let T := (Y*H+1)*(X*H+1)
    let G := radical (Nat.gcd (X*Y) T)
    29999*L H < 10000*L X ∧ 10000*L X < 30001*L H ∧
    100000 * (2*L H - L G) < L H := by
  intro T G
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
  have h₁ := log_radical_bound (1/20000000) (by norm_num) (by norm_num) B 1 A
    hB (by decide) (by rw [ha,hb,hx]; ring) (by simp) (ht.trans hxA)
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/20000000)*L A < L (radical (A*B)) at h₁
  have h₂ := log_radical_bound (1/20000000) (by norm_num) (by norm_num) U H V
    hu hH (by rw [hU,hV,hx]; ring)
    (by rw [hU,Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left _)
    (ht.trans (lmono hX hXV))
  rw [mul_right_comm U H V] at h₂
  change (1-1/20000000)*L V < L (radical (U*V*H)) at h₂
  have h₃ : (1-1/20000000)*L A < gain A B X Y + 2*L X := by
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
  have hbound := mass_estimate huv hxy hab 5
  norm_num at hbound
  have h₁₁ := lmono (pow_pos (mass_pos ..) 20000000) (not_lt.mp hm)
  rw [lpow] at h₁₁
  norm_num at h₁₁
  have ht' : 0 < A*B := by rw [hab]; exact Nat.mul_pos hxy huv
  have hgain := gain_eq ht' (show X*Y ∣ A*B by rw [hab]; exact dvd_mul_right ..)

  have hg : 0 < Nat.gcd (X*Y) T := Nat.gcd_pos_of_pos_left _ hxy
  have eq : G * radical (A*B) = radical (X*Y) * radical (U*V) := by
    rw [hab]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul _ _ id
  have h := congrArg L eq
  rw [lmul (rad_pos hg) (rad_pos ht'),lmul (rad_pos hxy) (rad_pos huv)] at h
  have hr : L G = L (radical (U*V)) - gain A B X Y := by unfold gain; linarith only [h]
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [h₁₁,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₂,hbound,hv',hx',hl,hp,hr]

theorem tight_modulus {X Y H A B : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000000) : ℝ) ≤ L X) (hl : 50000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000000) :
    ∃ D : ℕ, 0<D ∧ D^100000 < H ∧ H^2-1 ∣ D*(H*(X+Y)+1) ∧
      29999*L H < 10000*L X ∧ 10000*L X < 30001*L H := by
  let T := (Y*H+1)*(X*H+1)
  let G := radical (Nat.gcd (X*Y) T)
  obtain ⟨hu,hv,hg⟩ := critical_tight hx hy hh ha hb ht hl hm
  change 100000 * (2*L H - L G) < L H at hg
  obtain ⟨D,hG⟩ := (rad_dvd _).trans (shared (H:=H) hx)
  change H^2-1 = G*D at hG
  have h₀ : 0 < G*D := hG ▸ Nat.sub_pos_of_lt (one_lt_pow₀ hh (by decide))
  have hd := Nat.pos_of_mul_pos_left h₀
  have hD : D^100000 < H := by
    have h := lmono h₀ (show G*D ≤ H^2 by omega)
    rw [lmul (Nat.pos_of_mul_pos_right h₀) hd,lpow] at h
    by_contra! h'
    have h₂ := lmono (by omega : 0 < H) h'
    rw [lpow] at h₂
    norm_num at h h₂
    linarith only [hg,h,h₂]
  have h₁ : G ∣ H*(X+Y)+1 := by
    have h₂ : G ∣ X*Y := (rad_dvd _).trans (Nat.gcd_dvd_left ..)
    have h₃ : G ∣ T := (rad_dvd _).trans (Nat.gcd_dvd_right ..)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left h₂ (H^2))).mp
    rw [show X*Y*H^2+(H*(X+Y)+1)=T by unfold T; ring]
    exact h₃
  have h₄ : H^2-1 ∣ D*(H*(X+Y)+1) := by
    rw [hG,mul_comm _ D]
    exact Nat.mul_dvd_mul dvd_rfl h₁
  exact ⟨D,hd,hD,h₄,hu,hv⟩

end A211384ABC

#print axioms A211384ABC.tight_modulus
