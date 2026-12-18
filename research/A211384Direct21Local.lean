import A211384Direct21Ratio

/-!
# Localizing the strict decrease inside the given odd factor

For a neighbouring even index 2e, either a prime dividing k causes
a doubling decrease strictly before 2e, or the entire interval is
flat and the gcd at the two earlier terms is exactly a(j).
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple A211384Global
variable {j e α β : ℕ}

theorem local_binary (hj : 2≤j) (hk : 2≤k) (hs : k*j<e)
    (hp : a p=a (2*j)+1) (hu : a (2*e)+v=a (k*p)+u)
    (ho : u=0 ∧ v=1 ∨ u=1 ∧ v=0)
    (ha : 0<α) (hb : 0<β) (hx : mult k p∣α*a (k*j)) (hy : mult 2 e∣β*a (2*j))
    (h₁ : α*β≤ mult 2 e) (h₂ : α*β*(a e-a (k*j))≤ mult k p) :
    (∃ r s, Nat.Prime r ∧ r*s∣k ∧ 2*r*(j*s)<2*e ∧
      mult 2 (r*(j*s))< mult 2 (j*s)) ∨
    (mult k (2*j)=mult k j ∧ mult 2 (k*j)=mult 2 j ∧
     mult k p=mult k j ∧ mult 2 e=mult 2 j ∧
     Nat.gcd (a (k*j)) (a (2*j))=a j ∧
     ∀ i, k*j≤ i → i≤e → mult 2 i=mult 2 j) := by
  obtain ⟨h,ht⟩ := (cleared hj hk (by decide : 2≤2) hs hp hu ho ha hb hx hy).resolve_right
    (by omega)
  obtain ⟨w,hw,h₃,h₄,h₅⟩ := ratio h ht
  by_cases hh : w=1
  · rw [hh,one_mul] at h₃ h₄ h₅
    exact .inr ⟨h.steady.trans h₄.symm,ht.trans h₃.symm,h₄.symm,h₃.symm,h₅,
      fun i hi hi' => (((h.constant ht).2 i hi hi').trans ht).trans h₃.symm⟩
  have h₆ := Nat.mul_lt_mul_of_pos_right (by omega : 1<w)
    (h.scale.trans_le (mult_lower (by omega : 0<e) 2))
  rw [one_mul,←h₃,←ht,mul_comm k] at h₆
  obtain ⟨r,s,hr,hrs,h₇⟩ := local_drop h.pos h₆
  rw [mul_comm _ r] at h₇
  refine .inl ⟨r,s,hr,hrs,?_,h₇⟩
  have h₈ := (Nat.mul_le_mul_right j (Nat.le_of_dvd h.pos hrs)).trans_lt hs
  rw [show 2*r*(j*s)=2*(r*s*j) by ring]
  omega

end A211384Direct21
#print axioms A211384Direct21.local_binary
