import A211384Direct21Bounds

/-!
# The exact common multiplier in the exceptional branch

For every common pair (k,j) below the comparison, either the two
denominators incur a strict loss or Q_k(j) and Q_d(j) have the
same positive integral multiplier over the terminal quotients.
A multiplier greater than one gives an actual prime-scale decrease
when either k or d is odd.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple A211384Direct20
variable {e j w α β : ℕ}

theorem ratio (h : Endpoints k p d j e) (ht : mult d (k*j)=mult d e) :
    ∃ w, 0<w ∧ mult d j=w*mult d e ∧ mult k j=w*mult k p ∧
      Nat.gcd (a (k*j)) (a (d*j))=w*a j := by
  have hj := h.base
  have hj' : 0 < j := by omega
  have he := h.above
  have h₀ := (h.constant ht).1
  rw [ht] at h₀
  obtain ⟨w,hw⟩ := h₀
  rw [mul_comm] at hw
  have h₁ := h.scale.trans_le (mult_lower hj' d)
  have hw' := Nat.pos_of_mul_pos_right (show 0<w*mult d e by omega)
  have h₂ := h.scale.trans_le (mult_lower (by omega : 0<e) d)
  have h₃ := factor_identity k d hj'
  rw [ht,hw,h.steady,mul_right_comm w] at h₃
  have h₄ := Nat.eq_of_mul_eq_mul_right h₂ h₃
  have h₅ : (mult k p).Coprime (mult d e) :=
    (h.coprime.of_dvd_left (by rw [mult_eq];exact dvd_mul_right ..)).of_dvd_right
      (by rw [mult_eq];exact dvd_mul_right ..)
  refine ⟨w,hw',hw,h₄,?_⟩
  rw [mult_eq k j,mult_eq d j,h₄,hw,Nat.gcd_mul_right,Nat.gcd_mul_left,h₅.gcd_eq_one,mul_one]

theorem comparison (hj : 2≤j) (hk : 2≤k) (hd : 2≤d) (hs : k*j<e)
    (hp : a p=a (d*j)+1) (hu : a (d*e)+v=a (k*p)+u)
    (ho : u=0 ∧ v=1 ∨ u=1 ∧ v=0)
    (ha : 0<α) (hb : 0<β) (hx : mult k p∣α*a (k*j)) (hy : mult d e∣β*a (d*j))
    (h₁ : α*β≤ mult d e) (h₂ : α*β*(a e-a (k*j))≤ mult k p)
    (hn : d*e<n) (hod : ¬2∣d ∨ ¬2∣k) :
    Decrease n ∨
    (mult k (d*j)=mult k j ∧ mult d (k*j)=mult d j ∧
     mult k p=mult k j ∧ mult d e=mult d j ∧
     Nat.gcd (a (k*j)) (a (d*j))=a j ∧
     ∀ i, k*j≤ i → i≤e → mult d i=mult d j) := by
  by_cases hm : Decrease n
  · exact .inl hm
  obtain ⟨h,ht⟩ := (cleared hj hk hd hs hp hu ho ha hb hx hy).resolve_right (by omega)
  obtain ⟨hw,_,_,hf⟩ := h.flat ht hn hod hm
  obtain ⟨w,_,h₃,_,h₄⟩ := ratio h ht
  have h₅ := hf e hs.le le_rfl
  have h₆ := Nat.eq_of_mul_eq_mul_right (h.scale.trans_le (mult_lower (by omega : 0<e) d))
    (show w*mult d e=1*mult d e by rw [←h₃,one_mul,h₅])
  rw [h₆,one_mul] at h₄
  exact .inr ⟨h.steady.trans hw.symm,ht.trans h₅,hw.symm,h₅,h₄,hf⟩

end A211384Direct21
#print axioms A211384Direct21.ratio
#print axioms A211384Direct21.comparison
