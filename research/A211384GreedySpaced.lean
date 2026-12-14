import A211384GreedyNested

/-!
# A smaller counterexample from any repeated pair of divisors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem spaced {n i d t : ℕ} (hd : 26≤d) (hi : 2≤ i) (hl : i+t=n-1)
    (hs : i < n-1) (ha : d∣n) (hb : d-1∣n-1) (hc : ¬d.Prime)
    (hd' : d∣ i) (he' : d-1∣ i) (hu : Bad n) :
    let X := a d
    let Y := a (d-1)
    let S := a n-a i
    (Bad d ∧ Earlier n) ∨
      (X*(Y+1)≤(a d-a (d-1))*S ∧ X*(Y+1)≤M d*(cost i t+1)) := by
  intro X Y S
  have h₀ := increasing (show i < n by omega)
  have h₁ := increasing (show d-1<d by omega)
  obtain ⟨z,hz⟩ := Nat.dvd_sub (term_dvd ha) (term_dvd hd')
  have h₂ : 0<z := Nat.pos_of_mul_pos_left (show 0<a d*z by omega)
  have h₃ : Y∣S-1 := by
    rw [show S-1=a (n-1)-a i by unfold S;rw [hu.2.2.2.2];omega]
    exact Nat.dvd_sub (term_dvd hb) (term_dvd he')
  have h₄ : Y∣(X-Y)*z-1 := by
    rw [Nat.sub_mul,Nat.sub_right_comm]
    change Y∣a n-a i-1 at h₃
    rw [hz] at h₃
    exact Nat.dvd_sub h₃ (dvd_mul_right ..)
  have h₅ : d<n := (Nat.le_of_dvd (by omega) hd').trans_lt (by omega)
  by_cases he : a d=a (d-1)+1
  · have h : Bad d := ⟨by omega,hc,by omega,by omega,he⟩
    exact .inl ⟨h,d,h₅,h⟩
  have h₆ := Nat.le_mul_of_pos_right (X-Y) h₂
  have h₇ : Y≤(X-Y)*z-1 := Nat.le_of_dvd (by unfold X Y at *;omega) h₄
  have h₈ : X*(Y+1)≤(X-Y)*S := by
    rw [show S=X*z from hz,mul_left_comm]
    exact Nat.mul_le_mul_left X (by omega)
  have h₉ := cost_bound hi t
  rw [hl] at h₉
  have h₁₀ : S≤cost i t+1 := by unfold S;rw [hu.2.2.2.2];omega
  exact .inr ⟨h₈,h₈.trans (Nat.mul_le_mul (greedy _ (by omega)) h₁₀)⟩

#print axioms spaced
end A211384Greedy
