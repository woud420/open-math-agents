import A211384Track22PowerBack

/-!
# Three arithmetic cases for low quotients at odd prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem square_split (_hp : 1<p) : p^2-1=(p-1)*(p+1) := by
  rw [Nat.pow_two,Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem cube_split (_hp : 1<p) : p*p^2-1=(p-1)*(p^2+p+1) := by
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.pow_two]
  omega

theorem cube_three (he : p%3=1) : 3∣p^2+p+1 := by
  have hh : p^2%3=1 := by rw [Nat.pow_mod,he]
  omega

theorem Prior.split_two (h : Prior n) (hd : ¬2∣u) (hu : 0<u) (hv : 1<v)
    (he : x=2*u*v) (hl : 2*x<n) (hc : Q 2 x≤b) : Q 2 (2*v)≤b := by
  rw [he,Nat.mul_comm 2 u,Nat.mul_assoc] at hl hc
  exact Nat.le_trans (h.scale twoPrime (by omega) hu (.inr hd) hl) hc

theorem odd_mul_three (hu : ¬2∣u) : ¬2∣u*3 := by omega

theorem Prior.split_six (h : Prior n) (hd : ¬2∣u) (_hu : 0<u) (hv : 6≤v)
    (ht : 3∣v) (he : x=2*u*v) (hl : 2*x<n) (hc : Q 2 x≤b) :
    ∃ y, 3*y=2*v ∧ Q 2 y≤b := by
  obtain ⟨w,hw⟩ := ht
  subst v
  rw [Nat.mul_comm 2 u,Nat.mul_mul_mul_comm] at he
  rw [Nat.mul_comm 2 w] at he
  rw [he] at hl hc
  refine ⟨w*2,by omega,?_⟩
  exact Nat.le_trans (h.scale twoPrime (by omega) (by omega : 0<u*3)
    (.inr (odd_mul_three hd)) hl) hc

theorem low_tripling (hx : 0<x) (hy : y≤2*x) (hl : 3*x≤2*y)
    (ha : Q 2 x≤b) (hb : Q 2 y≤b) : Q 3 x≤b*b := by
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot,Nat.mul_assoc]
  exact low_chain hx hy hl ha hb

end A211384Rounding
#print axioms A211384Rounding.square_split
#print axioms A211384Rounding.cube_split
#print axioms A211384Rounding.cube_three
#print axioms A211384Rounding.Prior.split_two
#print axioms A211384Rounding.Prior.split_six
#print axioms A211384Rounding.low_tripling
