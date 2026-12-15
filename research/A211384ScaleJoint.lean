import A211384ScaleAny

/-!
# Integer quotients for two arbitrary columns

For 0<t<x write U=mult i x, V=mult i t and W=gcd(a(x),a(t)).
Then a(i) divides UVW, so each row gives a positive integer UVW/a(i).
At any row with U(a(i)−a(i−1))≤a(i), this integer increases strictly.
In particular, if xy≤n and D E a(n)≤a(x)a(y), where D=a(x)−a(t)
and E=a(y)−a(z)>1, then 2(DE)²<W a(y).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {x y n t i z : ℕ}

def joint (i x t : ℕ) := mult i x*mult i t*(a x).gcd (a t)/a i

theorem joint_eq (i x t : ℕ) :
    joint i x t*a i = mult i x*mult i t*(a x).gcd (a t) := by
  apply Nat.div_mul_cancel
  have h₀ := dvd_mul_of_dvd_left (term_dvd (dvd_mul_right i x)) (mult i t)
  have h₁ := dvd_mul_of_dvd_left (term_dvd (dvd_mul_right i t)) (mult i x)
  rw [mult_eq i x,mul_right_comm] at h₀
  rw [mult_eq i t,mul_right_comm,mul_comm (mult i t)] at h₁
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd h₀ h₁

theorem joint_pos (hx : 0<x) (ht : 0<t) (hi : 0< i) :
    0<joint i x t := by
  apply Nat.pos_of_mul_pos_right (b:=a i)
  rw [joint_eq]
  exact Nat.mul_pos (Nat.mul_pos (hi.trans_le (mult_lower hx _))
    (hi.trans_le (mult_lower ht _))) (Nat.gcd_pos_of_pos_left _ (pos _ hx))

theorem joint_step (hx : 0<x) (ht : 0<t) (hi : 2≤ i)
    (hs : mult i x*(a i-a (i-1))≤a i) :
    joint (i-1) x t<joint i x t := by
  have h₀ := mult_increasing hx (show i-1< i by omega)
  have h₁ := mult_increasing ht (show i-1< i by omega)
  change mult (i-1) x < mult i x at h₀
  change mult (i-1) t < mult i t at h₁
  have h₂ := Nat.mul_le_mul_right (a i) h₀
  rw [Nat.succ_mul] at h₂
  rw [Nat.mul_sub] at hs
  have h₃ : mult (i-1) x*a i≤mult i x*a (i-1) := by omega
  have h₄ := (show 0< i by omega).trans_le (mult_lower hx _)
  have h₅ := (Nat.mul_le_mul_right (mult (i-1) t) h₃).trans_lt
    (Nat.mul_lt_mul_of_pos_left h₁ (Nat.mul_pos h₄ (pos (i-1) (by omega))))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (i-1))
  apply Nat.lt_of_mul_lt_mul_right (a:=a i)
  rw [mul_right_comm (joint i x t),joint_eq,joint_eq,
    mul_right_comm (mult (i-1) x*_),mul_right_comm (mult i x*_),
    mul_right_comm (mult (i-1) x),mul_right_comm (mult i x)]
  exact Nat.mul_lt_mul_of_pos_right h₅ (Nat.gcd_pos_of_pos_left _ (pos _ hx))

theorem gap_upper (ht : 0<t) (hl : t<x) (hxy : x*y≤n)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    mult y x*((a x-a t)*(a y-a z))≤a y := by
  have h₀ := increasing.monotone ((mul_comm y x).le.trans hxy)
  rw [mult_eq y x] at h₀
  have h₁ := (Nat.mul_le_mul_left _ h₀).trans hs
  rw [←mul_assoc,mul_comm _ (mult y x),mul_comm (a x) (a y)] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega))

theorem gap_step (hl : t<x) (hy : 0<y)
    (hs : mult y x*(a x-a t)<a y) :
    mult y t<mult y x := by
  by_contra! h
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left hl hy)
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀)
    (Nat.dvd_sub (term_dvd (dvd_mul_right y x)) (term_dvd (dvd_mul_right y t)))
  rw [mult_eq y x,mult_eq y t] at h₁
  rw [Nat.mul_sub] at hs
  have h₂ := Nat.mul_le_mul_right (a t) h
  omega

theorem joint_interval (ht : 0<t) (hl : t<x) (hz : 0<z) (hz' : z≤y)
    (hs : mult y x*(a y-a z)≤a y) :
    joint z x t+(y-z)≤joint y x t := by
  have hx : 0<x := by omega
  induction y with
  | zero => omega
  | succ y ih =>
    rcases hz'.eq_or_lt with h|h
    · rw [h,Nat.sub_self,add_zero]
    have h₀ := mult_increasing hx (show y<y+1 by omega)
    change mult y x<mult (y+1) x at h₀
    have h₁ := (Nat.mul_le_mul_right (a (y+1)-a z) h₀).trans hs
    rw [Nat.succ_mul] at h₁
    have h₂ := increasing.monotone (show z≤y by omega)
    have h₃ := Nat.mul_le_mul_left (mult y x) (show a y-a z≤a (y+1)-a z by
      have := increasing (show y<y+1 by omega)
      omega)
    have h₄ := ih (by omega) (by omega)
    have h₅ := joint_step hx ht (show 2≤y+1 by omega)
      ((Nat.mul_le_mul_left _ (show a (y+1)-a (y+1-1)≤a (y+1)-a z by rw [Nat.add_sub_cancel];omega)).trans hs)
    rw [Nat.add_sub_cancel] at h₅
    omega

theorem joint_square (ht : 0<t) (hl : t<x) (hz : 0<z) (hz' : z<y)
    (hxy : x*y≤n) (hg : 1<a y-a z)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    (joint z x t+(y-z))*((a x-a t)*(a y-a z))^2 < (a x).gcd (a t)*a y := by
  let d := a x-a t
  let e := a y-a z
  let W := (a x).gcd (a t)
  let U := mult y x
  let V := mult y t
  have hx : 0<x := by omega
  have hy : 0<y := by omega
  have hd : 0<d := Nat.sub_pos_of_lt (increasing hl)
  have he : 1<e := hg
  have hw : 0<W := Nat.gcd_pos_of_pos_left _ (pos _ hx)
  have hu : 0<U := hy.trans_le (mult_lower hx y)
  have h₀ : U*(d*e)≤a y := gap_upper ht hl hxy hs
  have h₁ : U*e≤a y := (Nat.mul_le_mul_left U (Nat.le_mul_of_pos_left e hd)).trans h₀
  have h₂ : U*d<a y := by
    rw [←mul_assoc] at h₀
    exact (show U*d<U*d*e by simpa using
      Nat.mul_lt_mul_of_pos_left he (Nat.mul_pos hu hd)).trans_le h₀
  have h₃ : V<U := gap_step hl hy h₂
  have h₄ := joint_interval ht hl hz hz'.le h₁
  have h₅ : joint y x t*a y < U*U*W := by
    rw [joint_eq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₃ hu) hw
  have h₆ : 0<(d*e)^2 := pow_pos (Nat.mul_pos hd (by omega)) _
  apply Nat.lt_of_mul_lt_mul_right (a:=a y)
  calc
    _ = (joint z x t+(y-z))*a y*(d*e)^2 := mul_right_comm _ _ _
    _ ≤ joint y x t*a y*(d*e)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₄)
    _ < U*U*W*(d*e)^2 := Nat.mul_lt_mul_of_pos_right h₅ h₆
    _ = W*(U*(d*e))^2 := by ring
    _ ≤ W*(a y)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₀ _)
    _ = _ := by rw [sq,mul_assoc]

theorem interval_square (ht : 0<t) (hl : t<x) (hz : 0<z) (hz' : z<y)
    (hxy : x*y≤n) (hg : 1<a y-a z)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    (1+(y-z))*((a x-a t)*(a y-a z))^2 < (a x).gcd (a t)*a y :=
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (joint_pos (by omega : 0<x) ht hz) _)).trans_lt (joint_square ht hl hz hz' hxy hg hs)

end A211384Global
#print axioms A211384Global.joint_square
#print axioms A211384Global.interval_square
