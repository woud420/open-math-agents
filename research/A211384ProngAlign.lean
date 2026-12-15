import A211384ProngCross

/-!
# A jump in every aligned earlier interval

Suppose a(2e)−a(2b)≤a(b) and the doubling quotient drops at n in (b,e].
Each interval [i(t−1),it] in [b,e] containing the drop has a related
jump at t provided a(e)−a(b)≤a(t).  Indeed the quotient a(it)/a(t)
cannot increase and the doubling quotient decreases strictly.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem narrow_decrease {i x y : ℕ} (hxy : x<y)
    (hw : a (i*y)≤a (i*x)+a y) (hi : 0< i) (hx : 0<x) :
    mult i y≤ mult i x := by
  have h₀ := hi.trans_le (mult_lower hx i)
  have h₁ := Nat.mul_lt_mul_of_pos_left (increasing hxy) h₀
  rw [mult_eq i y,mult_eq i x] at hw
  by_contra! h
  have h₂ := Nat.mul_le_mul_right (a y) (show mult i x+1≤ mult i y by omega)
  rw [add_mul,one_mul] at h₂
  omega

theorem aligned_jump {b e i t : ℕ} (hb : 0<b) (ht : 3≤t)
    (hl : b≤ i*(t-1)) (hr : i*t≤e)
    (hw : a e≤a b+a t)
    (h : mult 2 (i*t)< mult 2 (i*(t-1))) :
    let v := mult 2 (i*t)
    mult i t≤ mult i (t-1) ∧
    a (t-1)<v*(a t-a (t-1)) ∧ a t<(v+1)*M t ∧
    (v≤a (t-1) → ¬t.Prime) := by
  intro v
  have hi := Nat.pos_of_mul_pos_right (hb.trans_le hl)
  have h₁ := increasing.monotone hl
  have h₂ := increasing.monotone hr
  have h₃ := narrow_decrease (show t-1<t by omega)
    (show a (i*t)≤a (i*(t-1))+a t by omega) hi (by omega)
  have h₄ := increasing (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (by omega : t-1<t) hi) (show 0<2 by decide))
  rw [mult_eq 2 (i*(t-1)),mult_eq 2 (i*t),mult_eq i (t-1),mult_eq i t] at h₄
  have h₅ : (v+1)*a (t-1)<v*a t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=mult i t)
    rw [mul_left_comm (mult i t),mul_left_comm (mult i t) v]
    exact lt_of_le_of_lt (Nat.mul_le_mul (show v+1≤ mult 2 (i*(t-1)) from h)
      (Nat.mul_le_mul_right _ h₃)) h₄
  rw [add_mul,one_mul] at h₅
  have h₆ : a (t-1)<v*(a t-a (t-1)) := by rw [Nat.mul_sub];omega
  have h₇ := greedy t ht
  have h₈ := Nat.mul_le_mul_left v h₇
  refine ⟨h₃,h₆,by rw [add_mul,one_mul];omega,?_⟩
  intro h' hp
  rw [OMA.A211384.prime_increment t ht hp,Nat.add_sub_cancel_left,mul_one] at h₆
  omega

theorem aligned_drop {b e n i t : ℕ} (hb : 0<b) (ht : 3≤t)
    (hl : b≤ i*(t-1)) (hl' : i*(t-1)<n) (hr' : n≤ i*t) (hr : i*t≤e)
    (hw : a e≤a b+a t) (hw' : a (2*e)≤a (2*b)+a b)
    (h : mult 2 n< mult 2 (n-1)) :
    let v := mult 2 (i*t)
    mult i t≤ mult i (t-1) ∧
    a (t-1)<v*(a t-a (t-1)) ∧ a t<(v+1)*M t ∧
    (v≤a (t-1) → ¬t.Prime) := by
  have hm (x y : ℕ) (hx : b≤x) (hxy : x≤y) (hy : y≤e) : mult 2 y≤ mult 2 x := by
    rcases hxy.eq_or_lt with rfl|hxy
    · exact le_rfl
    have h₀ := increasing.monotone (Nat.mul_le_mul_left 2 hx)
    have h₁ := increasing.monotone (Nat.mul_le_mul_left 2 hy)
    have h₂ := increasing.monotone (hx.trans hxy.le)
    exact narrow_decrease hxy (by omega) (by decide) (by omega)
  have h₀ := hm (i*(t-1)) (n-1) hl (by omega) (by omega)
  have h₁ := hm n (i*t) (by omega) hr' hr
  exact aligned_jump hb ht hl hr hw (by omega)

#print axioms aligned_drop
end A211384Prong
