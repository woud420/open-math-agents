import A211384GreedySide

/-!
# Bounding the smaller product at an exact square with a prime half-index
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem exact_double {p q : ℕ} (hp₀ : 25≤p) (hu : Bad (p^2)) (hp : p.Prime) (hq : q.Prime)
    (he : p+1=2*q) (hmin : ¬Earlier (p^2)) (ha : a (p^2)=a p^2) :
    let K := mult 2 (q-1)
    let L := mult 2 q
    let P := a (p+1)
    let X := a p
    ∃ m z r, 2≤m ∧ 0<z ∧ 2≤r ∧ a (q*p)=m*a q*X ∧
      a (p^2+p)=X*P*z ∧ m*r=L*z ∧ m<K ∧ m*a q+(q-2)≤a (p-1) ∧
      (P*z-X)*X≤cost (p^2) p := by
  intro K L P X
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : a (p-1)*scale p+1=a p := by
    apply Nat.eq_of_mul_eq_mul_right (pos p hp.pos)
    rw [←sq,←ha,hu.2.2.2.2,(scale_eq hp (by omega) hu).2,h₀]
    ring
  have h₂ : p-1=2*(q-1) := by omega
  have h₃ : q-1∣p-1 := h₂.symm ▸ dvd_mul_left ..
  have h₄ : q∣p+1 := he.symm ▸ dvd_mul_left ..
  obtain ⟨m,z,r,hm,hz,h₅,h₆,h₇,hr,h₈,h₉⟩ := two_sides hp₀ hu hp hq (by omega)
    (by omega) h₃ h₄ hmin
  rw [he,Nat.mul_div_cancel _ hq.pos] at hr
  rw [h₁] at h₉
  rw [he,mult_eq 2 q] at h₇
  have h₁₀ : m*a q+(q-2)≤a (p-1) := by omega
  have h₁₁ : a (p-1)=K*a (q-1) := by rw [h₂]; exact mult_eq ..
  have h₁₂ := Nat.mul_lt_mul_of_pos_left (increasing (show q-1<q by omega)) (by omega : 0<m)
  refine ⟨m,z,r,hm,hz,hr,h₅,h₆,?_,?_,h₁₀,h₉⟩
  · apply Nat.eq_of_mul_eq_mul_right (pos q hq.pos)
    rw [mul_right_comm m, h₇,mul_right_comm L]
  exact Nat.lt_of_mul_lt_mul_right (show m*a (q-1)<K*a (q-1) by omega)

#print axioms exact_double
end A211384Greedy
