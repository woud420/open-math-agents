import A211384Track22TriBudget

/-!
# Power cancellation for the three amplification alternatives
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem tri_cancel (hb : 0<b) (hd : 0<d) (hj : 0<j)
    (hc : d^(j+k)≤b^m*d^k) (he : m≤250*j) : d≤b^250 := by
  rw [Nat.pow_add] at hc
  have hv := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hd)
  apply (Nat.pow_le_pow_iff_left (by omega : j≠0)).mp
  rw [←Nat.pow_mul]
  exact Nat.le_trans hv (Nat.pow_le_pow_right hb he)

theorem tri_single (hb : 0<b) (hd : 0<d) (ht : 300≤t)
    (hg : d^2≤b^5*u) (hu : u^(35*t)≤b*d^(56*t+96)) : d≤b^250 := by
  have hi := Nat.pow_le_pow_left hg (35*t)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hi
  have hh := Nat.le_trans hi (Nat.mul_le_mul_left _ hu)
  rw [←Nat.mul_assoc (b^_),←Nat.pow_succ,
    show 2*(35*t)=14*t-96+(56*t+96) by omega] at hh
  exact tri_cancel hb hd (by omega) hh (by omega)

theorem tri_narrow_cost (hb : 0<b) (hd : 0<d) (ht : 300≤t)
    (hg : d^12≤b^30*u^5) (hu : u^(24*t)≤b*d^(56*t+96)) : d≤b^250 := by
  have hi := Nat.pow_le_pow_left hg (24*t)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 5 (24*t),
    Nat.pow_mul u] at hi
  have hh := Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 5))
  rw [Nat.mul_pow b,←Nat.pow_mul,←Nat.mul_assoc (b^_),←Nat.pow_add,
    show 12*(24*t)=8*t-480+(56*t+96)*5 by omega] at hh
  exact tri_cancel hb hd (by omega) hh (by omega)

theorem tri_double_cost (hb : 0<b) (hd : 0<d) (he : 0<i) (ht : 300≤t)
    (hg : d^4≤b^5*u) (hf : i^4≤b^3*v)
    (hu : u^(35*t)≤b*(d*i)^(56*t+96)) (hv : v^(24*t)≤b*(d*i)^(56*t+96)) :
    d*i≤b^250 := by
  have h₁ := Nat.mul_le_mul hg hf
  rw [←Nat.mul_pow,Nat.mul_mul_mul_comm,←Nat.pow_add] at h₁
  have hi := Nat.pow_le_pow_left h₁ (840*t)
  rw [Nat.mul_pow (b^(5+3)),←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow u] at hi
  have hr := Nat.mul_le_mul (Nat.pow_le_pow_left hu 24) (Nat.pow_le_pow_left hv 35)
  rw [←Nat.pow_mul,←Nat.pow_mul,show 35*t*24=840*t by omega,
    show 24*t*35=840*t by omega,←Nat.pow_add] at hr
  have hh := Nat.le_trans hi (Nat.mul_le_mul_left _ hr)
  rw [Nat.mul_pow b,←Nat.pow_mul,←Nat.mul_assoc (b^_),←Nat.pow_add,
    show 4*(840*t)=56*t-5664+(56*t+96)*(24+35) by omega] at hh
  exact tri_cancel hb (Nat.mul_pos hd he) (by omega) hh (by omega)

theorem TriGain.cancel (h : TriGain y b d i) (hb : 0<b) (hd : 0<d) (hi : 0<i)
    (ht : 300≤t) (hc : TriBudget y b (d*i) t) : d*i≤b^250 := by
  cases h with
  | one z hz hl hg => exact tri_single hb (Nat.mul_pos hd hi) ht hg (hc.triple z hz hl)
  | two z w hz hl hw hy hg hf =>
    exact tri_double_cost hb hd hi ht hg hf (hc.triple z hz hl) (hc.five w hw hy)
  | narrow z hz hl hg =>
    exact tri_narrow_cost hb (Nat.mul_pos hd hi) ht hg (hc.five z hz hl)

end A211384Rounding
#print axioms A211384Rounding.tri_cancel
#print axioms A211384Rounding.tri_single
#print axioms A211384Rounding.tri_narrow_cost
#print axioms A211384Rounding.tri_double_cost
#print axioms A211384Rounding.TriGain.cancel
