import A211384Direct21Actual

/-!
# Rigidity of the two reduced denominators

At a neighbouring pair of terms, no reduced denominator product
strictly larger than one can satisfy both size tests. When the
product equals one the first test is automatic.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {j e : ℕ}

private theorem denom_one (hu : 0<u) (hx : u∣x) : denom u x=1 := by
  rw [denom,Nat.gcd_eq_left hx,Nat.div_self hu]

theorem rigid (hj : 2≤j) (hk : 2≤k) (hs : k*j<e)
    (hp : a p=a (2*j)+1) (hu : a (2*e)+v=a (k*p)+u)
    (ho : u=0 ∧ v=1 ∨ u=1 ∧ v=0)
    (h₁ : denominatorProduct k p j e≤ mult 2 e)
    (h₂ : denominatorProduct k p j e*(a e-a (k*j))≤ mult k p) :
    denominatorProduct k p j e=1 ∧
    ∃ w, 0<w ∧ mult 2 j=w*mult 2 e ∧ mult k j=w*mult k p ∧
      Nat.gcd (a (k*j)) (a (2*j))=w*a j := by
  have hp' : 0<p := by
    by_contra! hh
    have := increasing.monotone (show p≤2*j by omega)
    omega
  have h₃ := (by omega : 0<k).trans_le (mult_lower hp' k)
  have h₄ := (by decide : 0<2).trans_le (mult_lower (by omega : 0<e) 2)
  obtain ⟨ha,hx⟩ := reduce h₃ (a (k*j))
  obtain ⟨hb,hy⟩ := reduce h₄ (a (2*j))
  unfold denominatorProduct at *
  obtain ⟨h,ht⟩ := (cleared hj hk (by decide : 2≤2) hs hp hu ho ha hb hx hy).resolve_right
    (by omega)
  obtain ⟨w,hw,h₅,h₆,h₇⟩ := ratio h ht
  have h₈ : mult k p∣a (k*j) := by
    rw [mult_eq,h₆];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₉ : mult 2 e∣a (2*j) := by
    rw [mult_eq,h₅];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact ⟨by rw [denom_one h₃ h₈,denom_one h₄ h₉,one_mul],w,hw,h₅,h₆,h₇⟩

end A211384Direct21
#print axioms A211384Direct21.rigid
