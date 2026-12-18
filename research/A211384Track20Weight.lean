import A211384Track20Integral

/-!
# Descent from an upper bound on the part shared by the end quotient and the predecessor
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
variable {K L T : ℕ}

theorem rounding (hd : 26≤d) (hn : ¬d.Prime)
    (hh : 0<K) (he : L*a (d-1)+T=K*a d)
    (ha : T<K+K.gcd (a (d-1))) (hb : K<T+K.gcd (a (d-1))) :
    Bad d ∨
      (T=K ∧ a d / M d ≤ K.gcd (a (d-1)) ∧
        ∃ w, 0<w ∧ a d=a (d-1)+1+missing (a (d-1)) K*w ∧
          L=K+missing K (a (d-1))*w) := by
  have h₀ := pos _ (by omega : 0<d-1)
  obtain ⟨h₁,h₂⟩ := residual h₀ (increasing (by omega : d-1<d)) hh he ha hb
  rcases h₂ with h|⟨w,hw,h₃,h₄⟩
  · exact .inl ⟨by omega,hn,by omega,by omega,h.1⟩
  refine .inr ⟨h₁,?_,w,hw,h₃,h₄⟩
  have h₅ := Nat.le_mul_of_pos_right (missing (a (d-1)) K) hw
  have h₆ := greedy d (by omega)
  have h₇ := Nat.mul_le_mul_left (K.gcd (a (d-1))) (show
    missing (a (d-1)) K + 1≤ M d by omega)
  have h₈ := Nat.gcd_pos_of_pos_left (a (d-1)) hh
  rw [mul_add,mul_one,missing,Nat.gcd_comm K,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.gcd_comm _ K] at h₇
  have h₉ := recurrence d (by omega)
  change a d=(a (d-1)/M d+1)*M d at h₉
  rw [h₉,Nat.mul_div_cancel _ (modulus_pos (by omega))]
  by_contra! ht
  have h₁₀ := Nat.mul_le_mul_right (M d) (show K.gcd (a (d-1))≤a (d-1)/M d by omega)
  have := Nat.div_mul_le_self (a (d-1)) (M d)
  omega

theorem weight_descent (hd : 26≤d) (hn : ¬d.Prime) (hk : 2≤k)
    (hu : Bad (k*d))
    (ha : a (k*d-1)+1<a (k*(d-1))+mult k d+(mult k d).gcd (a (d-1)))
    (hb : a (k*(d-1))+mult k d<a (k*d-1)+1+(mult k d).gcd (a (d-1)))
    (hw : (mult k d).gcd (a (d-1)) < a d / M d) : Bad d ∧ Earlier (k*d) := by
  have h := increasing (Nat.mul_lt_mul_of_pos_left (by omega : d-1<d) (by omega : 0<k))
  have h₁ := hu.2.2.2.2
  have h₂ : 0< mult k d := (show 0<k by omega).trans_le (mult_lower (by omega) k)
  have h₃ := rounding (L:=mult k (d-1)) (T:=a (k*d)-a (k*(d-1))) hd hn h₂
    (by rw [←mult_eq,←mult_eq];omega) (by omega) (by omega)
  have h₄ := h₃.resolve_right (fun h' => hw.not_ge h'.2.1)
  refine ⟨h₄,d,?_,h₄⟩
  simpa using Nat.mul_lt_mul_of_pos_right (show 1<k by omega) (show 0<d by omega)

end A211384Track20
#print axioms A211384Track20.rounding
#print axioms A211384Track20.weight_descent
