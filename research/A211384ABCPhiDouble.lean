import A211384ABCPhiThree

/-!
# Doubled indices below an exceptional cubic jump

Divisibility at p(p−1) and p(p+1) pins down the term at 2p.
The upper adjacent index then has only one possible quotient.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


theorem doubled {p : ℕ} (hp₅ : 5≤p) (hp : p.Prime)
    (hS : a (p^2-1)=4*a p*a (p-1))
    (hZ : a (p^2+p)=a p*((4*a (p-1)-1)*3)) :
    a (2*p)=3*a p := by
  have hX := pos _ hp.pos
  have hY := pos (p-1) (by omega)
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hy : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p-1 by omega))
  obtain ⟨f,hf⟩ := term_dvd (dvd_mul_left p 2)
  have hf₀ := Nat.pos_of_mul_pos_left (show 0<a p*f by rw [←hf];exact pos _ (by omega))
  have ht : 3∣a (2*p) := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right ..))
  rw [hf] at ht
  have ht' := (Nat.prime_three.dvd_mul.mp ht).resolve_left (by omega)
  have h₀ := term_dvd (show 2*p∣p^2+p by
    rw [sq,←Nat.mul_succ,mul_comm 2];exact Nat.mul_dvd_mul_left p (by omega))
  rw [hf,hZ] at h₀
  have h₁ := Nat.dvd_of_mul_dvd_mul_left hX h₀
  have h₂ : a p*a (p-1) ∣ a (p*(p-1)) := by
    have hc : (a p).Coprime (a (p-1)) := by rw [hx];exact Nat.coprime_self_add_left.mpr (by simp)
    exact hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))
  obtain ⟨c,hc⟩ := h₂
  have hc₀ := Nat.pos_of_mul_pos_left (show 0<a p*a (p-1)*c by
    rw [←hc];exact pos _ (Nat.mul_pos hp.pos (by omega)))
  have hc₁ : c<4 := by
    have h := increasing (show p*(p-1)<p^2-1 by rw [sq,Nat.mul_sub,mul_one];have : p≤p*p := Nat.le_mul_of_pos_right _ hp.pos;omega)
    rw [hc,hS,show 4*a p*a (p-1)=a p*a (p-1)*4 by ring] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have h₃ := term_dvd (show 2*p∣p*(p-1) by
    rw [mul_comm 2];exact Nat.mul_dvd_mul_left p (by omega))
  rw [hc,hf,mul_assoc] at h₃
  have h₄ := Nat.dvd_of_mul_dvd_mul_left hX h₃
  have h₅ : f∣3*c := by
    have h := dvd_mul_of_dvd_left h₁ c
    apply (Nat.dvd_add_right h).mp
    rw [show (4*a (p-1)-1)*3*c+3*c=12*(a (p-1)*c) by
      rw [←add_mul,show (4*a (p-1)-1)*3+3=12*a (p-1) by omega,mul_assoc]]
    exact dvd_mul_of_dvd_right h₄ _
  have h₆ := Nat.le_of_dvd (by omega : 0<3*c) h₅
  have : f≤9 := by omega
  have h₇ : f=3 := by interval_cases f <;> omega
  rw [hf,h₇,mul_comm]

theorem doubled_pair {p : ℕ} (hp₅ : 5≤p) (hp : p.Prime)
    (hS : a (p^2-1)=4*a p*a (p-1))
    (hZ : a (p^2+p)=a p*((4*a (p-1)-1)*3))
    (hP : a (p+1)∣3*a p) :
    a (2*p)=3*a p ∧ 2*a (p+1)=3*a p ∧ a (2*(p-1))=2*a (p-1) := by
  have h := doubled hp₅ hp hS hZ
  have hX := pos _ hp.pos
  have hY : 5≤a (p-1) :=
    (show 5≤a 4 by decide).trans (increasing.monotone (by omega))
  have hx := OMA.A211384.prime_increment _ (by omega) hp
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hy : 3∣a (p-1) := (show 3∣a 2 by decide).trans (term_dvd
    (show 2∣p-1 by omega))
  refine ⟨h,?_,?_⟩
  · obtain ⟨j,hj⟩ := hP
    have h₁ := increasing (show p+1<2*p by omega)
    have h₂ := increasing (show p<p+1 by omega)
    have h₃ : j<3 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a (p+1))
      omega
    interval_cases j <;> omega
  obtain ⟨e,he⟩ := term_dvd (dvd_mul_left (p-1) 2)
  have hl := increasing (show p-1<2*(p-1) by omega)
  have hu := increasing (show 2*(p-1)<2*p by omega)
  have he₀ : e<4 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (p-1))
    omega
  have hd := term_dvd (show 2*(p-1)∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact Nat.mul_dvd_mul_right (show 2∣p+1 by omega) (p-1))
  rw [he,hS,mul_comm (4*a p)] at hd
  have hd' := Nat.dvd_of_mul_dvd_mul_left (show 0<a (p-1) by omega) hd
  interval_cases e <;> omega

#print axioms doubled
#print axioms doubled_pair
end A211384Bridge.Phi
