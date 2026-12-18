import A211384Track21InteriorGeneral

/-!
# Comparing all earlier doublings using one odd factor

Write t=q-p and F(i)=a(it)/a(t). For x dividing y and 2yc dividing l,
put 2j=cl+2. Then F(2xj)>F(x)F(c)V and F(2yj)≤F(y)F(c)(V+1).
When four divides l, j is odd. Comparing at j gives a bound on
the doubling quotient at yt by the one at xt.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

private theorem mixed_eq (hd : 0< d) (x y : ℕ) :
    mult (x*y) d=mult x (y*d)*mult y d := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hd)
  rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←mult_eq]

private theorem mixed_ge (he : ¬Decrease n) (hd : 2≤d)
    (hx : 0< x) (hy : ¬2∣y) (ht : x*y*d< n) :
    mult x d*mult y d ≤ mult (x*y) d := by
  rw [mixed_eq (show 0< d by omega)]
  exact Nat.mul_le_mul_right _ (mono_product he hx hd (by omega) (.inr hy) ht)

private theorem mixed_at (he : ¬Decrease n) (hd : 2≤d) (hx : 0< x)
    (hr : r∣x) (hy : ¬2∣y) (ht : x*y*d< n) :
    mult x d*mult (r*y) d ≤ mult (x*y) d*mult r d := by
  obtain ⟨s,hs⟩ := hr
  have hs₀ := Nat.pos_of_mul_pos_left (show 0<r*s by omega)
  have hr₀ := Nat.pos_of_mul_pos_right (show 0<r*s by omega)
  have h₀ := mixed_ge he (hd.trans (Nat.le_mul_of_pos_left _ hr₀)) hs₀ hy
    (by rw [hs] at ht;convert ht using 1;ring)
  have hd' : 0< d := by omega
  rw [hs,mul_comm r s,mixed_eq hd' s r,mul_comm r y,mixed_eq hd' y r,
    mul_right_comm s r y,mixed_eq hd' (s*y) r]
  have h₁ := Nat.mul_le_mul_right (mult r d*mult r d) h₀
  convert h₁ using 1 <;> ring


private theorem mixed_cancel {A B D X Y : ℕ} (_hx : 0< x) (hy : 0< y)
    (_hc : 0< c) (hd : D≤V) (h₀ : x*(c*V)< X)
    (h₁ : Y≤y*c*(V+1)) (h₂ : A*X≤Y*B)
    (ha : A=r*y) (hb : B=D*x) (hr : 0< r) : r≤D := by
  have h₃ := (Nat.mul_lt_mul_of_pos_left h₀ (ha.symm ▸ Nat.mul_pos hr hy : 0< A)).trans_le
    (h₂.trans (Nat.mul_le_mul_right _ h₁))
  rw [ha,hb] at h₃
  have h₄ : r*V<D*(V+1) := by
    have h₄ : r*V*(x*y*c)<D*(V+1)*(x*y*c) := by
      rw [show r*V*(x*y*c)=r*y*(x*(c*V)) by ring,
        show D*(V+1)*(x*y*c)=y*c*(V+1)*(D*x) by ring]
      exact h₃
    exact Nat.lt_of_mul_lt_mul_right h₄
  by_contra! hh
  have := Nat.mul_le_mul_right V (show D+1≤r from hh)
  nlinarith

theorem mixed_compare (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 4∣l) (hc : 2≤c) (ho : ¬2∣c) (hxy : x∣y)
    (hy : 2*y*c∣l) :
    mult 2 (y*(q-p)) ≤ mult 2 (x*(q-p)) := by
  have f := width_start h he
  have hd := f.width
  have hd' : 0< q-p := by omega
  have hy₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos hy h.size))
  have hx₀ := Nat.pos_of_dvd_of_pos hxy hy₀
  have hc₀ : 0< c := by omega
  have hy₁ : y*c∣l := (show y*c∣2*y*c by rw [mul_assoc];exact dvd_mul_left ..).trans hy
  have hc₁ : c∣l := (dvd_mul_left ..).trans hy₁
  have hy₂ : y∣l := (dvd_mul_right ..).trans hy₁
  have hx₁ : 2*x∣l := (Nat.mul_dvd_mul_left 2 hxy).trans ((dvd_mul_right ..).trans hy)
  have hx₂ := Nat.le_of_dvd hy₀ hxy
  let j := c*l/2+1
  have hcl := dvd_mul_of_dvd_right hl c
  have hj : ¬2∣j := by unfold j;omega
  have hj' : 2*j=c*l+2 := by unfold j;omega
  have hj₁ : ¬2∣c*l+1 := by omega
  have h₀ : 2*y*j≤y*c*(l+1) := by
    rw [mul_comm 2 y,mul_assoc y, hj',mul_assoc y,Nat.mul_succ c]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₁ : y*c*(l+1)*(q-p)< n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd h.size hy₁))).trans_lt f.top
  have h₂ := (Nat.mul_le_mul_right _ h₀).trans_lt h₁
  have h₃ : x*(c*l+1)<2*x*j := by
    rw [mul_comm 2 x,mul_assoc x,hj']
    exact Nat.mul_lt_mul_of_pos_left (by omega) hx₀
  have h₄ : x*(c*l+1)*(q-p)< n := (Nat.mul_le_mul_right _
    (h₃.le.trans (Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hx₂)))).trans_lt h₂
  have h₅ : mult c (q-p)*V< mult (c*l+1) (q-p) := by
    rw [←h.odd_factor he hc₁ ho (dvd_refl l),←f.low,←mixed_eq hd']
    exact mult_increasing hd' (Nat.lt_succ_self _)
  have h₆ := (Nat.mul_lt_mul_of_pos_left h₅ (hx₀.trans_le (mult_lower hd' x))).trans_le
    (mixed_ge he hd hx₀ hj₁ h₄)
  have h₇ : mult (2*y*j) (q-p) ≤ mult y (q-p)*mult c (q-p)*(V+1) := by
    have h₇' : mult (y*c) (q-p)=mult y (q-p)*mult c (q-p) := by
      rw [mul_comm y c,mixed_eq hd',h.odd_factor he hc₁ ho hy₂,mul_comm]
    rw [←h₇',←h.row_at_right he hy₁,h.cofactor.2.1,←f.high,←mixed_eq hd']
    exact (mult_increasing hd').monotone h₀
  have h₈ := mixed_at he hd (show 0<2*y by omega) (Nat.mul_dvd_mul_left 2 hxy) hj h₂
  have h₉ : mult 2 (x*(q-p)) ≤ V := by
    have h₁₀ := (mult_increasing hd').monotone (Nat.le_of_dvd h.size hx₁)
    change mult (2*x) (q-p)≤ mult l (q-p) at h₁₀
    rw [mixed_eq hd',f.low] at h₁₀
    exact (Nat.le_mul_of_pos_right _ (hx₀.trans_le (mult_lower hd' x))).trans h₁₀
  exact mixed_cancel (hx₀.trans_le (mult_lower hd' _)) (hy₀.trans_le (mult_lower hd' _))
    (hc₀.trans_le (mult_lower hd' _)) h₉ (h₆.trans (mult_increasing hd' h₃)) h₇ h₈
    (mixed_eq hd' _ _) (mixed_eq hd' _ _) ((by decide : 0<2).trans_le (mult_lower (Nat.mul_pos hy₀ hd') _))

end A211384Track20
#print axioms A211384Track20.mixed_compare
