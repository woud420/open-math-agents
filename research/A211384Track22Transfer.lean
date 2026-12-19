import A211384Track22Successor

/-!
# Two disjoint intervals transferring a tripling bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem two_intervals (ha : 0<t) (ht : t≤u) (hl : 2*u≤v) (hv : v≤3*t)
    (hc : Q 2 (3*t)≤b) : Q 2 u*Q 2 v≤b*Q 3 t := by
  apply Nat.le_of_mul_le_mul_right _ (positive ha)
  have hh := Nat.mul_le_mul_left (Q 2 u) (term_mono ht)
  rw [quot] at hh
  have hi := Nat.mul_le_mul_left (Q 2 v) (Nat.le_trans hh (term_mono hl))
  rw [quot] at hi
  have hu := Nat.mul_le_mul_right (a (3*t)) hc
  rw [quot] at hu
  rw [Nat.mul_comm (Q 2 u),Nat.mul_assoc,Nat.mul_assoc b,quot]
  exact Nat.le_trans hi (Nat.le_trans (term_mono (by omega)) hu)

theorem from_triple (hx : 1<x) (hu : u≤2*x) (hv : y≤2*u) (hc : Q 2 x≤b)
    (hg : a (3*x)≤b*a y) : Q 3 x≤b*b*Q 2 u := by
  have he := Nat.mul_le_mul_right (a x) hc
  rw [quot] at he
  have hh := Nat.le_trans (term_mono hu) he
  have hi := Nat.mul_le_mul_left (Q 2 u) hh
  rw [quot] at hi
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.mul_assoc b b,Nat.mul_assoc b,Nat.mul_assoc,
    Nat.mul_left_comm b (Q 2 u)]
  exact Nat.le_trans hg (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono hv) hi))

theorem Prior.window_transfer (h : Prior n) (hx : 1<x) (hu : 1<u) (hk : ¬2∣k)
    (hs : 0<k) (hl : k*u≤3*t) (hn : 2*(3*t)<n)
    (hv : u≤2*x) (hy : y≤2*u) (hc : Q 2 x≤b)
    (hg : a (3*x)≤b*a y) : Q 3 x≤b*b*Q 2 (k*u) := by
  have ht := Nat.mul_le_mul_left 2 hl
  have he := h.scale twoPrime hu hs (.inr hk) (by omega)
  exact Nat.le_trans (from_triple hx hv hy hc hg) (Nat.mul_le_mul_left _ he)

theorem multiply_windows (ha : w≤b*b*u) (hb : w≤b*b*v) (hl : u*v≤b*z) :
    w*w≤b^5*z := by
  have hi := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm] at hi
  have hv := Nat.le_trans hi (Nat.mul_le_mul_left _ hl)
  rw [←Nat.mul_assoc _ b z,←Nat.pow_two (b*b),←Nat.pow_two b,←Nat.pow_mul,←Nat.pow_succ] at hv
  exact hv

end A211384Rounding
#print axioms A211384Rounding.two_intervals
#print axioms A211384Rounding.from_triple
#print axioms A211384Rounding.Prior.window_transfer
#print axioms A211384Rounding.multiply_windows
