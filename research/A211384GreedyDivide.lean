import A211384GreedyLocate

/-!
# The nearest available multiples on either side of a prefix quotient
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def stride (k d : ℕ) := M (k*d)/a d

theorem stride_eq {d k : ℕ} (hk : 2≤k) (hd : 2≤d) :
    M (k*d)=a d*stride k d := by
  symm
  exact Nat.mul_div_cancel' (Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left d k,by nlinarith⟩))

theorem stride_dvd {d k : ℕ} (hk : 2≤k) (hd : 2≤d) :
    stride k d ∣ mult k d := by
  have h := modulus_dvd (show 3≤k*d by nlinarith)
  rw [stride_eq hk hd,mult_eq,mul_comm _ (a d)] at h
  exact Nat.dvd_of_mul_dvd_mul_left (pos _ (by omega)) h

theorem spacing_quotient {R K L : ℕ} (hr : 0<R) (hk : R∣K) :
    K+(L%R) ≤ L ∨ L+(R-L%R) ≤ K := by
  have h := Nat.mod_add_div L R
  have h' := Nat.mod_lt L hr
  obtain ⟨t,ht⟩ := hk
  rcases le_or_gt t (L/R) with h₀|h₀
  · have := Nat.mul_le_mul_left R h₀
    omega
  have h₁ := Nat.mul_le_mul_left R (show L/R+1≤t by omega)
  rw [mul_add,mul_one] at h₁
  omega

theorem adjacent_quotients {d k : ℕ} (hk : 2≤k) (hd : 3≤d) (hu : Bad (k*d)) :
    let K := mult k d
    let L := mult k (d-1)
    let G := a d-a (d-1)
    let R := stride k d
    let t := L%R
    let T := a (k*d)-a (left k d)
    (K+t≤L ∧ t*a d+T≤L*G) ∨
    (L+(R-t)≤K ∧ (R-t)*a d+L*G≤window k d) := by
  intro K L G R t T
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : a (left k d)+L*G=L*a d := by
    rw [left,mult_eq,←mul_add,show a (d-1)+G=a d from Nat.add_sub_of_le h₀.le]
  have h₂ := increasing (show left k d < k*d from Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have h₃ : a (left k d)+T=K*a d := (Nat.add_sub_of_le h₂.le).trans (mult_eq ..)
  have h₄ : 0<R := Nat.pos_of_dvd_of_pos (stride_dvd hk (by omega))
    (lt_of_lt_of_le (by omega : 0<k) (mult_lower (by omega) _))
  rcases spacing_quotient (L:=L) h₄ (stride_dvd hk (by omega)) with h|h
  · change K+t≤L at h
    have h₅ := Nat.mul_le_mul_right (a d) h
    rw [add_mul] at h₅
    exact .inl ⟨h,by omega⟩
  change L+(R-t)≤K at h
  have h₅ := Nat.mul_le_mul_right (a d) h
  rw [add_mul] at h₅
  have h₆ : T≤window k d := (window_test hd hk hu).2.1
  exact .inr ⟨h,by omega⟩

#print axioms adjacent_quotients
end A211384Greedy
