import A211384Aligned20Factors
import A211384Track20WidthKeep

/-!
# Two bounds on the same quotient at any aligned gap

Write l=xc=ru with c odd, x and u even and r dividing x.
The odd index j=cu+1 gives xj=lu+x, so if r<c the index r(xj+1)
remains below the top of the grid. Comparing F(xj) and F(xj+1)
to different rows eliminates the parity obstacle.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

private theorem product_eq (hd : 0< d) (x y : ℕ) :
    mult (x*y) d=mult x (y*d)*mult y d := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hd)
  rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←mult_eq]

private theorem product_ge (he : ¬Decrease n) (hd : 2≤d)
    (hx : 0< x) (hy : ¬2∣y) (ht : x*y*d< n) :
    mult x d*mult y d ≤ mult (x*y) d := by
  rw [product_eq (show 0< d by omega)]
  exact Nat.mul_le_mul_right _ (mono_product he hx hd (by omega) (.inr hy) ht)

private theorem product_at (he : ¬Decrease n) (hd : 2≤d) (hx : 0< x)
    (hr : r∣x) (hy : ¬2∣y) (ht : x*y*d< n) :
    mult x d*mult (r*y) d ≤ mult (x*y) d*mult r d := by
  obtain ⟨s,hs⟩ := hr
  have hs₀ := Nat.pos_of_mul_pos_left (show 0<r*s by omega)
  have hr₀ := Nat.pos_of_mul_pos_right (show 0<r*s by omega)
  have h₀ := product_ge he (hd.trans (Nat.le_mul_of_pos_left _ hr₀)) hs₀ hy
    (by rw [hs] at ht;convert ht using 1;ring)
  have hd' : 0< d := by omega
  rw [hs,mul_comm r s,product_eq hd' s r,mul_comm r y,product_eq hd' y r,
    mul_right_comm s r y,product_eq hd' (s*y) r]
  have h₁ := Nat.mul_le_mul_right (mult r d*mult r d) h₀
  convert h₁ using 1 <;> ring

private theorem upper_cost (_hv : 2≤V) (h : V*V<(V+1)*x) : V≤x := by
  by_contra! hh
  have := Nat.mul_le_mul_left (V+1) (show x+1≤V from hh)
  nlinarith

theorem general_split (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : x*c=l) (hc : ¬2∣c) (hx : 2∣x) (hr : r∣x)
    (hu : r*u=l) (ho : 2∣u) (hrs : r<c) :
    mult r (q-p)*mult u (q-p)=V := by
  have h₀ := h.limits.2.1
  have hx₀ := Nat.pos_of_mul_pos_right (show 0< x*c by omega)
  have hr₀ := Nat.pos_of_mul_pos_right (show 0< r*u by omega)
  have hc₀ := Nat.pos_of_mul_pos_left (show 0< x*c by omega)
  have hu₀ := Nat.pos_of_mul_pos_left (show 0< r*u by omega)
  have hu₁ : u∣l := ⟨r,hu.symm.trans (mul_comm ..)⟩
  have hc₁ : c∣l := ⟨x,hl.symm.trans (mul_comm ..)⟩
  have hx₁ : x∣l := ⟨c,hl.symm⟩
  have f := width_start h he
  have hd := f.width
  have hd' : 0< q-p := by omega
  have hv := h₀.trans ((mult_lower hd' l).trans_eq f.low)
  let j := c*u+1
  have hj : ¬2∣j := by have := dvd_mul_of_dvd_right ho c;unfold j;omega
  have hj' : ¬2∣x*j+1 := by have := dvd_mul_of_dvd_left hx j;omega
  have h₁ : x+1≤u := by
    apply Nat.le_of_mul_le_mul_left _ hr₀
    have h := Nat.mul_le_mul_left x (show r+1≤c from hrs)
    have := Nat.le_of_dvd hx₀ hr
    rw [Nat.mul_succ,hl,mul_comm] at h
    rw [Nat.mul_succ]
    omega
  have h₂ : x*j+1≤u*(l+1) := by
    have : x*j=l*u+x := by unfold j;rw [←hl];ring
    rw [this,Nat.mul_succ u,mul_comm u l]
    omega
  have h₃ : r*(x*j+1)≤l*(l+1) := by
    simpa only [←mul_assoc,hu] using Nat.mul_le_mul_left r h₂
  have h₄ := (Nat.mul_le_mul_right (q-p) h₃).trans_lt f.top
  have h₅ : x*j*(q-p)< n :=
    (Nat.mul_le_mul_right _ ((Nat.le_succ (x*j)).trans (Nat.le_mul_of_pos_left _ hr₀))).trans_lt h₄
  have h₆ : mult c (q-p)*mult x (q-p)=V := by
    rw [←h.odd_factor he hc₁ hc hx₁,←product_eq hd',mul_comm c x,hl,f.low]
  have h₇ : mult (r*j) (q-p)>mult c (q-p)*V := by
    rw [←h.odd_factor he hc₁ hc (dvd_refl l),←f.low,←product_eq hd']
    apply mult_increasing hd'
    unfold j
    rw [Nat.mul_succ,mul_left_comm r c u,hu]
    omega
  have h₈ := (Nat.mul_lt_mul_of_pos_left h₇ (hx₀.trans_le (mult_lower hd' x))).trans_le
    (product_at he hd hx₀ hr hj h₅)
  have h₉ : mult (x*j+1) (q-p)≤ mult u (q-p)*(V+1) := by
    rw [←h.row_at_right he hu₁,h.cofactor.2.1,←f.high,←product_eq hd']
    exact (mult_increasing hd').monotone h₂
  have h₁₀ : mult (x*j) (q-p)< mult (x*j+1) (q-p) := mult_increasing hd' (Nat.lt_succ_self _)
  have h₁₁ := Nat.mul_le_mul_right (mult r (q-p)) (h₁₀.le.trans h₉)
  have h₁₂ := h₈.trans_le h₁₁
  rw [←mul_assoc,mul_comm (mult x _),h₆,mul_comm (mult u _),mul_assoc,
    mul_comm (mult u _)] at h₁₂
  have h₁₃ : mult c (q-p)*mult u (q-p)< mult j (q-p) := by
    rw [←h.odd_factor he hc₁ hc hu₁,←product_eq hd']
    exact mult_increasing hd' (Nat.lt_succ_self _)
  have h₁₄ := (Nat.mul_lt_mul_of_pos_left h₁₃ (hx₀.trans_le (mult_lower hd' x))).trans_le
    (product_ge he hd hx₀ hj h₅)
  have h₁₅ := (Nat.mul_lt_mul_of_pos_left (h₁₄.trans h₁₀) (hr₀.trans_le (mult_lower hd' r))).trans_le
    (product_ge he hd hr₀ hj' h₄)
  have h₁₆ : mult (r*(x*j+1)) (q-p)≤V*(V+1) := by
    have h₁₇ : mult (l*(l+1)) (q-p)=V*(V+1) := by rw [product_eq hd',f.across,f.high]
    exact ((mult_increasing hd').monotone h₃).trans_eq h₁₇
  have h₁₇ := h₁₅.trans_le h₁₆
  rw [←mul_assoc (mult x _),mul_comm (mult x _),h₆,mul_left_comm] at h₁₇
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h₁₇)) (upper_cost hv h₁₂)

end A211384Track20
#print axioms A211384Track20.general_split
