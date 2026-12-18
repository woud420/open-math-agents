import A211384Track20Weight

/-!
# A joint bound for the jump parameter and the greedy multiplier
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {K L T w : ℕ}

theorem joint (hd : 3≤d) (hh : 0<K)
    (h : a d=a (d-1)+1+missing (a (d-1)) K*w) :
    (a d/M d - 1)*w < K.gcd (a (d-1)) := by
  let b := missing (a (d-1)) K
  let g := K.gcd (a (d-1))
  have hb : g*b=a (d-1) := by
    unfold g b missing
    rw [Nat.gcd_comm K,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have hy := pos _ (show 0<d-1 by omega)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hh
  have hv := greedy d hd
  have hz : b*w<M d := by unfold b;omega
  have hr := recurrence d hd
  change a d=(a (d-1)/M d+1)*M d at hr
  rw [hr,Nat.mul_div_cancel _ (modulus_pos hd),Nat.add_sub_cancel]
  by_contra! hu
  have h₁ := Nat.mul_le_mul_right b hu
  rw [hb,mul_assoc,mul_comm w] at h₁
  have h₂ : 0<a (d-1)/M d := Nat.pos_of_mul_pos_right (by omega :
    0<a (d-1)/M d*(b*w))
  have h₃ := Nat.mul_lt_mul_of_pos_left hz h₂
  have h₄ := Nat.div_mul_le_self (a (d-1)) (M d)
  omega

theorem obstruction (hd : 26≤d) (hn : ¬d.Prime) (hk : 2≤k)
    (hu : Bad (k*d)) (hm : ¬Earlier (k*d))
    (hv : K=mult k d)
    (h₀ : T=a (k*d-1)+1-a (k*(d-1)))
    (h₁ : T<K+K.gcd (a (d-1))) (h₂ : K<T+K.gcd (a (d-1))) :
    T=K ∧ a k∣K ∧
    ∃ w, 0<w ∧ (a d/M d-1)*w<K.gcd (a (d-1)) ∧
      a d=a (d-1)+1+missing (a (d-1)) K*w ∧
      mult k (d-1)=K+missing K (a (d-1))*w := by
  have h := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) (by omega : 0<k))
  have h₃ := hu.2.2.2.2
  have h₄ : 0<K := hv ▸ (show 0<k by omega).trans_le (mult_lower (by omega : 0<d) k)
  have h₅ : mult k (d-1)*a (d-1)+T=K*a d := by
    rw [hv,←mult_eq,←mult_eq];omega
  have h₆ := rounding hd hn h₄ h₅ h₁ h₂
  have h₇ : d<k*d := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1<k by omega) (show 0<d by omega)
  obtain ⟨h₈,_,w,hw,h₉,h₁₀⟩ := h₆.resolve_left (fun ht => hm ⟨d,h₇,ht⟩)
  refine ⟨h₈,?_,w,hw,joint (by omega) h₄ h₉,h₉,h₁₀⟩
  rw [←h₈,h₀,←h₃]
  exact Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_right ..))

end A211384Track20
#print axioms A211384Track20.joint
#print axioms A211384Track20.obstruction
