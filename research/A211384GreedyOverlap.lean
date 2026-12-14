import A211384GreedyOnce

/-!
# A shared doubling quotient two blocks apart at a prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem overlap_indices {p : ℕ} (hp : p.Prime) (hp₀ : 5≤p) :
    twiceBack (p^2) p=(p-1)^2 ∧
    2*(p-1)∣(p-1)^2 ∧ 2*(p-1)∣p^2-1 ∧
    p^2-p=p*(p-1) ∧ p^2-2*p=p*(p-2) := by
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have h : p-1=2*j := by omega
  have h₀ : p^2-2*p+1=(p-1)^2 := by
    have := Nat.mul_le_mul_right p (by omega : 2≤p)
    rw [←sq] at this
    rw [h];nlinarith [Nat.sub_add_cancel this]
  refine ⟨h₀,?_,?_,?_,?_⟩
  · rw [sq]; exact mul_dvd_mul (by omega) dvd_rfl
  · rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact mul_dvd_mul (by omega) dvd_rfl
  · rw [Nat.mul_sub,mul_one,sq]
  rw [Nat.mul_sub,mul_comm p 2,sq]

theorem overlap_dvd {p H c s : ℕ} (hp : p.Prime) (hp₀ : 5≤p)
    (h : a (p^2-1)=a (p-1)*(a p*H+1))
    (h' : a (p*(p-1))=a (p-1)*(a p*c))
    (hs : a (p*(p-1))=a ((p-1)^2)+s*a (p-1)) :
    mult 2 (p-1) ∣ s*H+c := by
  obtain ⟨_,h₁,h₂,_⟩ := overlap_indices hp hp₀
  have h₃ := term_dvd h₁
  have h₄ := term_dvd h₂
  rw [mult_eq 2 (p-1),mul_comm] at h₃ h₄
  rw [h] at h₄
  have h₆ := Nat.dvd_sub (dvd_mul_of_dvd_left h₄ c)
    (dvd_mul_of_dvd_left h₃ H)
  have h₇ : a (p-1)*(a p*H+1)*c = a ((p-1)^2)*H+a (p-1)*(s*H+c) := by
    nlinarith only [congrArg (fun z => z*H) (h'.symm.trans hs)]
  rw [h₇,Nat.add_sub_cancel_left] at h₆
  exact Nat.dvd_of_mul_dvd_mul_left (pos _ (by omega)) h₆

#print axioms overlap_dvd
end A211384Greedy
