import A211384MidPower
import A211384TripleExactProduct
import A211384GrowthTripleHigh

/-!
# Descent from a recovered quotient at any prime divisor with no cofactor cutoff
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 3200

variable {p q r m n x y N h : ℕ}

private theorem transfer_base {b z : ℕ} (hm : 0 < m)
    (hb : b ≤ x) (hz : 2^128 * x^3 ≤ y)
    (hg : n^83 * y^37 ≤ (2*1664100)^83 * z^37) :
    n^83*(2^79*b)^37 ≤ (2*m)^83*z^37 := by
  have h₃ : 2^128*b ≤ y :=
    (Nat.mul_le_mul_left (2^128) (hb.trans (Nat.le_self_pow (by decide : 3 ≠ 0) x))).trans hz
  have h₅ := Nat.pow_le_pow_left h₃ 37
  rw [mul_pow] at h₅
  have h₆ : (2*1664100)^83*(2^79)^37 ≤ (2^128)^37 := by decide
  rw [mul_pow (2^79)]
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0<(2*1664100:ℕ)) 83)
  calc
    _ = n^83*((2*1664100)^83*(2^79)^37*b^37) := by
      rw [mul_left_comm ((2*1664100)^83) (n^83),←mul_assoc _ _ (b^37)]
    _ ≤ n^83*y^37 := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h₆).trans h₅)
    _ ≤ _ := hg.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))

/-- The small starting index admits an extra factor 2^79 after passing the finite interval. -/
theorem small_transfer (hm : 0 < m) (hm' : m ≤ 48000)
    (hl : 1664100≤n) (hu : n≤N) (he : ¬Earlier N) :
    n^83*(2^79*a m)^37 ≤ (2*m)^83*(a n)^37 :=
  transfer_base (x:=a 48000) (y:=a 1664100) hm (increasing.monotone hm')
    A211384GrowthTriple.high_ratio (superquadratic (by decide) hl hu he)

theorem all_transfer (hm : 0 < m) (hmn : m≤n)
    (hl : 1664100≤n) (hu : n≤N) (he : ¬Earlier N) :
    n^83*(a m)^37 ≤ (2*m)^83*(a n)^37 := by
  by_cases hx : 600 ≤ m
  · exact superquadratic hx hmn hu he
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ (by decide : 0<2^79)) _)).trans (small_transfer hm (by omega) hl hu he)

/-- A doubling quotient of two forces growth at every divisor. -/
theorem all_scales (hd : 7≤h*m) (hv : mult 2 (h*m)=2)
    (he : ¬Earlier (2*(h*m))) : h^83 ≤ (2*mult h m)^37 := by
  have ht := low_double hd hv
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<h*m)
  have hh := Nat.pos_of_mul_pos_right (by omega : 0<h*m)
  have h₁ := Nat.le_mul_of_pos_left m hh
  have h₂ := all_transfer hm (by omega) (by omega) le_rfl he
  rw [mult_eq 2 (h*m),hv,mult_eq h m,←mul_assoc 2 (mult h m),mul_pow (2*mult h m),
    show 2*(h*m)=2*m*h by ring,mul_pow (2*m) h,mul_assoc] at h₂
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_left h₂ (by positivity)) (pow_pos (pos m hm) _)

theorem recovered (hp : p.Prime) (hd : 8≤p*m) (hv : mult 2 (p*m)=2)
    (hw : 2 < mult 2 (p*m-1)) (he : ¬Earlier (2*(p*m))) (i : ℕ) :
    p^83 ≤ (4*lowerTerms p m i)^37 := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have ha := (drop_two hd hv hw).2.1
  have hb := lower_exact hp hd hv hw i
  have hc : mult p m ≤ 2*lowerTerms p m i := by
    apply Nat.le_of_mul_le_mul_left _ (pos m hm)
    rw [mul_comm (a m),←mult_eq,mul_left_comm,←hb]
    omega
  refine (all_scales (by omega) hv he).trans (Nat.pow_le_pow_left ?_ _)
  omega

theorem triple_descent (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hb : (4*(cost p q r * cost p r q * excess p q r))^37 < p^83) :
    Earlier (2*(p*q*r)) := by
  by_contra he
  rw [←exact_product hp hq hr hv hw 0] at hb
  have hd := eight hp hq hr
  rw [mul_assoc p q r] at hd hv hw he
  exact hb.not_ge (recovered hp hd hv hw he 0)

end A211384Short.Mid
#print axioms A211384Short.Mid.small_transfer
#print axioms A211384Short.Mid.all_transfer
#print axioms A211384Short.Mid.all_scales
#print axioms A211384Short.Mid.recovered
#print axioms A211384Short.Mid.triple_descent
