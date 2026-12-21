import A211384Track22FiniteGreedyOriginFiveResult

/-!
# A certificate for a pair or triple of the seven deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginPackPair (a b c : Nat) :=
  ∃ k m, 0<k ∧ 0<m ∧ k≤50 ∧ m≤50 ∧ (¬2∣k ∨ ¬2∣m) ∧
    7*c≤k*a ∧ 7*c≤m*b ∧ m<a ∧ k<b

def OriginPackTriple (a b c d e : Nat) :=
  ∃ k m j i, 0<k ∧ 0<m ∧ 0<j ∧ 0< i ∧ k≤50 ∧ m≤50 ∧ j≤50 ∧ i≤50 ∧
    (¬2∣k ∨ ¬2∣m) ∧ (¬2∣j ∨ ¬2∣i) ∧ 7*d≤k*a ∧ 7*d≤m*b ∧
    7*e*m<j*a ∧ 7*e*k<j*b ∧ i*j<7*e ∧ 7*e≤ i*c ∧ j<c

def OriginPackSeven (r s t u v w : Nat) :=
  (OriginPackPair 7 s r ∧ OriginPackPair r t t ∧ OriginPackTriple u v w u s) ∨
  (OriginPackPair 7 t s ∧ OriginPackPair r s t ∧ OriginPackTriple u v w u r) ∨
  (OriginPackPair 7 u s ∧ OriginPackPair r t u ∧ OriginPackTriple s v w t r) ∨
  (OriginPackPair 7 u r ∧ OriginPackPair r s s ∧ OriginPackTriple t v w t u)


theorem origin_pack_high (hx : 200000000≤x) (hp : 0<p) (hv : 0<v)
    (hl : p≤400) (hn : k≤50) (hm : m≤50) (hh : m*p<j*v) (hj : j≤50) (hw : v≤100) :
    m*(x/v)+k*m≤j*(x/p) := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hn hm) (Nat.mul_le_mul hl hw)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hj hw) hl
  have h₃ := Nat.lt_mul_div_succ x hp
  rw [Nat.mul_succ] at h₃
  have h₄ := Nat.mul_le_mul_left (j*v) h₃.le
  rw [Nat.mul_add] at h₄
  have h₅ := Nat.mul_le_mul_right x (show m*p+1≤j*v from hh)
  rw [Nat.succ_mul] at h₅
  have h₆ := Nat.mul_le_mul_left (m*p) (Nat.mul_div_le x v)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hv)
  rw [Nat.add_mul,show m*(x/v)*(p*v)=m*p*(v*(x/v)) by ac_rfl,
    show j*(x/p)*(p*v)=j*v*(p*(x/p)) by ac_rfl]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_pack_high
