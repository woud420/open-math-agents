import A211384ABCCross

/-!
# New prime divisors at square indices

For a unit step write X = a(p) = Y+1 and A = a(p²) = B+1.
Then A = XU and B = YV where U = YH+1, V = XH+1 and U+H = V.
The radical shared by XY and UV divides H²−1. Applying effective abc
to both additions forces a large product of primes new to XY when H ≥ 2.
No condition on the factorization of any sequence term is required.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1000000

theorem split_square {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) :
    ∃ H : ℕ, 0 < H ∧ a (p^2) = a p*(a (p-1)*H+1) ∧
      a (p^2-1) = a (p-1)*(a p*H+1) := by
  have hx := OMA.A211384.prime_increment _ hp3 hp
  have hy := pos (p-1) (by omega)
  have h₀ := increasing (show p < p^2 by nlinarith)
  have h₁ : p-1 ∣ p^2-1 := by
    use p+1
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,sq]
    omega
  have hd := Nat.dvd_sub (term_dvd (show p ∣ p^2 by rw [sq]; exact dvd_mul_right ..))
    (dvd_refl (a p))
  have hd' := Nat.dvd_sub (term_dvd h₁) (dvd_refl (a (p-1)))
  have hc : Nat.Coprime (a p) (a (p-1)) := by
    rw [hx,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  rw [show a (p^2-1)-a (p-1) = a (p^2)-a p by omega] at hd'
  obtain ⟨H,hH⟩ := hc.mul_dvd_of_dvd_of_dvd hd hd'
  have hh := Nat.pos_of_mul_pos_left (show 0 < a p*a (p-1)*H by omega)
  have ha : a (p^2) = a p*(a (p-1)*H+1) := by
    rw [mul_add,mul_one,← mul_assoc,← hH]
    omega
  refine ⟨H,hh,ha,?_⟩
  rw [mul_add,mul_one,← mul_assoc,mul_comm (a (p-1)),← hH]
  omega

theorem shared {X Y H : ℕ} (hx : X = Y+1) :
    Nat.gcd (X*Y) ((Y*H+1)*(X*H+1)) ∣ H^2-1 := by
  let g := Nat.gcd (X*Y) ((Y*H+1)*(X*H+1))
  have hd : g ∣ (Y*H+1)*(X*H+1) := Nat.gcd_dvd_right ..
  have he : g ∣ X*Y := Nat.gcd_dvd_left ..
  have h : (Y*H+1)*(X*H+1)*(H*(X+Y)) + 1 =
      (Y*H+1)*(X*H+1) + X*Y*(H^2*(H*(X+Y)+3)) + H^2 := by
    rw [hx]
    ring
  have hm := Nat.dvd_sub (dvd_mul_of_dvd_left hd (H*(X+Y)))
    (dvd_add hd (dvd_mul_of_dvd_left he (H^2*(H*(X+Y)+3))))
  rw [show (Y*H+1)*(X*H+1)*(H*(X+Y)) -
    ((Y*H+1)*(X*H+1) + X*Y*(H^2*(H*(X+Y)+3))) = H^2-1 by omega] at hm
  exact hm

/-- Log of the product of the distinct prime divisors of AB outside XY,
when XY divides AB. -/
noncomputable def gain (A B X Y : ℕ) : ℝ :=
  L (radical (A*B)) - L (radical (X*Y))

private theorem compare_radicals {A B X Y H U V : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (hu : U = Y*H+1) (hv : V = X*H+1)
    (ha : A = X*U) (hb : B = Y*V) :
    L (radical (U*V)) ≤ gain A B X Y + 2*L H := by
  have hxy : 0 < X*Y := Nat.mul_pos (by omega) hy
  have huv : 0 < U*V := by rw [hu,hv]; positivity
  let g := Nat.gcd (X*Y) (U*V)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hxy
  have hd : g ∣ H^2-1 := by unfold g; rw [hu,hv]; exact shared hx
  have hl := lmono (rad_pos hg) (le_trans (Nat.le_of_dvd (show 0 < H^2-1 by
    have : 1 < H^2 := one_lt_pow₀ hh (by decide)
    omega) ((rad_dvd g).trans hd)) (Nat.sub_le _ _))
  rw [lpow] at hl
  norm_num at hl
  have eq : radical g * radical (A*B) = radical (X*Y) * radical (U*V) := by
    rw [ha,hb,mul_mul_mul_comm X U Y V]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul _ _ id
  have hab : 0 < A*B := by rw [ha,hb,mul_mul_mul_comm X U Y V]; exact Nat.mul_pos hxy huv
  have h := congrArg L eq
  rw [lmul (rad_pos hg) (rad_pos hab),lmul (rad_pos hxy) (rad_pos huv)] at h
  unfold gain
  linarith only [h,hl]

private theorem geometry {A X Y H U V : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (hu : U = Y*H+1) (hv : V = X*H+1)
    (ha : A = X*U) :
    L A ≤ L X + L V ∧ L H + 2*L X ≤ L A + L 2 := by
  have hx₀ : 0 < X := by omega
  have hu₀ : 0 < U := by omega
  have hh₀ : 0 < H := by omega
  have h₁ : U ≤ V := by rw [hu,hv]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have h₂ : H*X ≤ U*2 := by
    have h := Nat.mul_le_mul_right H (show X ≤ Y*2 by omega)
    rw [hu,mul_comm H X]
    exact h.trans (by nlinarith)
  have h₃ := lmono (Nat.mul_pos hh₀ hx₀) h₂
  rw [lmul hh₀ hx₀,lmul hu₀ (by decide)] at h₃
  rw [ha,lmul hx₀ hu₀]
  constructor
  · linarith [lmono hu₀ h₁]
  · linarith

/-- Two applications of abc at heights A and V. -/
theorem new_primes {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/100) : ℝ) ≤ L X) (hl : 110*L 2 ≤ L X) :
    L A < 8 * gain A B X Y := by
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
  have h₁ := log_radical_bound (1/100) (by norm_num) (by norm_num) B 1 A
    hB (by decide) (by rw [ha,hb,hx]; ring) (by simp) (ht.trans hxA)
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/100)*L A < L (radical (A*B)) at h₁
  have h₂ := log_radical_bound (1/100) (by norm_num) (by norm_num) U H V
    hu hH (by rw [hU,hV,hx]; ring)
    (by rw [hU,Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left _)
    (ht.trans (lmono hX hXV))
  rw [mul_right_comm U H V] at h₂
  change (1-1/100)*L V < L (radical (U*V*H)) at h₂
  have h₃ : (1-1/100)*L A < gain A B X Y + 2*L X := by
    have hm := rad_le (Nat.mul_pos hX hy)
    rw [lmul hX hy] at hm
    unfold gain
    linarith only [h₁,hm,lmono hy (show Y ≤ X by omega)]
  have h₄ : (1-1/100)*L V < gain A B X Y + 3*L H := by
    linarith only [h₂, rad_mul (Nat.mul_pos hu hv) hH,rad_le hH,
      compare_radicals hx hy hh hU hV ha hb]
  obtain ⟨h₅,h₆⟩ := geometry hx hy hh hU hV ha
  linarith only [h₃,h₄,h₅,h₆,hxA,hl,lpos (by decide : 1 < (2 : ℕ))]

open Filter in
theorem eventually_square :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      a (p^2) = (a p)^2 ∨
      L (a (p^2)) < 8 * gain (a (p^2)) (a (p^2-1)) (a p) (a (p-1)) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/100) : ℝ)),
    h.eventually (eventually_ge_atTop (110*L 2)),eventually_ge_atTop 3] with p ht hl hp3 hp hu
  obtain ⟨H,hH,ha,hb⟩ := split_square hp hp3 hu
  have hx := OMA.A211384.prime_increment _ hp3 hp
  by_cases hh : H = 1
  · left
    rw [ha,hh,mul_one,← hx,sq]
  have h₀ := lmono hp.pos (increasing.id_le p)
  exact Or.inr (new_primes hx (pos _ (by omega)) (by omega : 1 < H) ha hb
    (le_trans ht h₀) (le_trans hl h₀))

end A211384ABC
