import A211384Dual18Generic

/-!
# Joint necessary conditions on both quotients at any doubling loss

The estimate at the second starting point is stronger when the deleted
index itself has a large doubling quotient. Violation of either inequality
gives an earlier counterexample, including after other doubling losses.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

private theorem abstract_prior {b w : ℕ} (hm : 0< m) (hb : b≤x)
    (hx : 2^128*x^3≤y) (h₁ : n^12*y^5≤(2*1664100)^12*w^5) :
    n^12*b^5 ≤ (2*m)^12*w^5 := by
  have h₂ : (2*1664100)^12 ≤ (2^128:ℕ)^5 := by decide
  have h₃ : b≤x^3 := hb.trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) _)
  have h₄ := (Nat.mul_le_mul_left (2^128) h₃).trans hx
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<(2*1664100)^12)
  calc
    _ = n^12*((2*1664100)^12*b^5) := by rw [mul_left_comm]
    _ ≤ n^12*((2^128)^5*b^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂)
    _ ≤ n^12*y^5 := Nat.mul_le_mul_left _ (by rw [←mul_pow];exact Nat.pow_le_pow_left h₄ _)
    _ ≤ _ := h₁.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))

theorem prior_power (he : ¬Earlier (2*d)) (hm : 0< m) (h₀ : m≤n)
    (hn : 1664100≤n) (hu : n≤2*d) :
    n^12*a m^5 ≤ (2*m)^12*a n^5 := by
  by_cases hx : 600≤ m
  · exact before_power hx h₀ hu he
  exact abstract_prior (x:=a 48000) (y:=a 1664100) hm
    (increasing.monotone (by omega)) A211384GrowthTriple.high_ratio
    (before_power (by decide) hn hu he)

theorem prior_target (hd : 7≤p*m) (hv : mult 2 (p*m)=2) (he : ¬Earlier (2*(p*m))) (_hp : 0<p)
    (hx : 0<x) (hy : 2*(p*m)=x*y) : x^12 ≤ 2^12*mult x y^5 := by
  have hh := low_double hd hv
  have hy' : 0<y := Nat.pos_of_mul_pos_left (show 0<x*y by omega)
  have h := prior_power (m:=y) (n:=x*y) he hy' (Nat.le_mul_of_pos_left y hx) (by omega : 1664100≤x*y)
    hy.ge
  rw [mult_eq x y,mul_pow x y,mul_pow 2,mul_pow (mult x y)] at h
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (pow_pos hy' 12) (pow_pos (pos _ hy') 5))
  rw [mul_assoc (2^12),mul_left_comm (mult x y ^ 5),←mul_assoc (x^12),←mul_assoc (2^12) (y^12)]
  exact h

theorem prior_two_targets (hd : 7≤p*m) (hv : mult 2 (p*m)=2) (he : ¬Earlier (2*(p*m))) (hp : 0<p) :
    p^12 ≤ (2*mult p m)^5 ∧
    p^12*(mult 2 m)^5 ≤ 2^12*(2*mult p m)^5 := by
  have hn := low_double hd hv
  have hm : 0< m := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have hx : mult (2*p) m=mult 2 (p*m)*mult p m := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hm)
    rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←mult_eq]
  have hy : mult p (2*m)*mult 2 m=mult (2*p) m := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hm)
    rw [mul_assoc,←mult_eq,←mult_eq,←mult_eq,mul_left_comm,mul_assoc]
  have h₁ := prior_target hd hv he hp (by omega : 0<2*p) (by rw [mul_assoc] : 2*(p*m)=2*p*m)
  have h₂ := prior_target hd hv he hp hp (by rw [mul_left_comm] : 2*(p*m)=p*(2*m))
  rw [mul_pow,hx,hv] at h₁
  have h₃ := Nat.mul_le_mul_right ((mult 2 m)^5) h₂
  rw [mul_assoc (2^12),←mul_pow,hy,hx,hv] at h₃
  exact ⟨Nat.le_of_mul_le_mul_left h₁ (by decide),h₃⟩

variable {R : ℕ}

theorem joint_descent (hd : 7≤p*m) (hp : p.Prime) (hv : mult 2 (p*m)=2)
    (hk : 0<k) (ha : a (p*m)=R*M (p*m)) (hw : mult k (p*m)=v) (j : ℕ)
    (hx : let X := 2*R*AnyJump.lowerTerms p m k v R j
          X^5<p^12 ∨ 2^12*X^5<p^12*(mult 2 m)^5) : Earlier (2*(p*m)) := by
  by_contra he
  have hh := prior_two_targets hd hv he hp.pos
  rw [AnyJump.jump_eq hp (by omega) hk ha hw j,←mul_assoc] at hh
  exact hx.elim hh.1.not_gt hh.2.not_gt

theorem cofactor_descent (hd : 7≤p*m) (hp : 2≤p) (hv : mult 2 (p*m)=2)
    (hm : 60000≤ m)
    (hx : 2^113*mult p m ≤ p^93 ∨
      2^113*mult p m ≤ ((p-1)/2+1)^93*mult 2 m ∧ 3≤p) :
    EitherCross (p*m) := by
  by_contra he
  have h₁ := Nat.mul_lt_mul_of_pos_right (show p-1<p by omega) (show 0< m by omega)
  rcases hx with hh|⟨hh,hh'⟩
  · have hs := jump_power he hd hv hm (by omega) h₁
    rw [Nat.sub_add_cancel (by omega : 1≤p),mult_eq p m,←mul_assoc (2^113)] at hs
    exact hh.not_gt (Nat.lt_of_mul_lt_mul_right hs)
  have h₂ := Nat.mul_lt_mul_of_pos_right (show (p-1)/2*2<p by omega) (show 0< m by omega)
  rw [mul_assoc] at h₂
  have hs := jump_power he hd hv (by omega : 60000≤2*m) (by omega) h₂
  rw [mult_eq 2 m,mult_eq p m,←mul_assoc,←mul_assoc (2^113)] at hs
  exact hh.not_gt (Nat.lt_of_mul_lt_mul_right hs)

end A211384Dual18
#print axioms A211384Dual18.prior_two_targets
#print axioms A211384Dual18.joint_descent
#print axioms A211384Dual18.cofactor_descent
