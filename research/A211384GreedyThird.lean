import A211384GreedyLower

/-!
# Congruences at p+2 and the offset from qp
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem pair_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p+1=2*q)
    (hq₀ : 5≤q) :
    p%3=1 ∧ q%3=1 ∧ 3∣p+2 ∧ ¬(p+2).Prime ∧
      4∣a (p+2) ∧ 4∣a (q-1) ∧ a q%4=1 ∧ a p%4=1 := by
  have h₀ : ¬3∣p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₁ : ¬3∣q := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have hq₁ : q%3=1 := by
    by_contra h
    have h' : q=3*(q/3)+2 := by omega
    exact h₀ ⟨2*(q/3)+1,by omega⟩
  have h₂ : 3∣p+2 := ⟨2*(q/3)+1,by omega⟩
  have h₃ := show 4∣a 3 by decide
  have h₄ := h₃.trans (term_dvd (show 3∣q-1 by omega))
  have h₅ := h₃.trans (term_dvd (show 3∣p-1 by omega))
  have h₆ := OMA.A211384.prime_increment q (by omega) hq
  have h₇ := OMA.A211384.prime_increment p (by omega) hp
  exact ⟨by omega,by omega,h₂,fun h => ((Nat.dvd_prime h).mp h₂).elim
    (by omega) (by omega),h₃.trans (term_dvd h₂),h₄,by omega,by omega⟩

theorem pair_gap {p q m l : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p+1=2*q)
    (hq₀ : 5≤q) (hm : a (q*p)=m*a q*a p)
    (hl : a (q*p)-a (q*p-1)=m+a (q-1)*l) :
    let E := a q
    let K := mult 2 (q-1)
    let L := mult 2 q
    let F := a (q-1)
    let Z := a (p+2)
    let D := Z-a (p+1)
    let d := missing Z F
    K≤L → d∣m*(D-1+(L-K)*E)+l ∧
      d≤m*(D-1+(L-K)*E)+l ∨ D=1 := by
  intro E K L F Z D d h
  have h₀ := increasing (show p+1<p+2 by omega)
  have h₁ : a (p+1)=L*E := by rw [he];exact mult_eq ..
  have h₂ : K*E+1+(D-1+(L-K)*E)=Z := by
    have h₃ := Nat.mul_le_mul_right E h
    rw [Nat.sub_mul]
    unfold D Z
    omega
  have h₃ : q*p-1=(q-1)*(p+2) := by rw [Nat.sub_mul,one_mul,mul_add];omega
  have h₄ : a p=K*F+1 := by
    rw [OMA.A211384.prime_increment _ (by omega) hp,show p-1=2*(q-1) by omega,mult_eq]
  have h₅ : E=F+1 := OMA.A211384.prime_increment q (by omega) hq
  have h₆ := increasing (show q*p-1<q*p by have := Nat.mul_pos hq.pos hp.pos;omega)
  have h₇ : a (q*p)=m+F*(m*(K*E+1)) := by
    rw [hm,h₄,show a q=E from rfl,h₅];ring
  have h₈ : Z∣a (q*p-1) := term_dvd (by rw [h₃];exact dvd_mul_left ..)
  have h₉ : Z∣F*(m*(D-1+(L-K)*E)+l) := by
    have h₁₀ := Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left Z m) F) h₈
    have h₁₁ : F*(m*Z)=a (q*p-1)+F*(m*(D-1+(L-K)*E)+l) := by
      rw [←h₂,mul_add,mul_add F,mul_add F]
      change a (q*p)-a (q*p-1)=m+F*l at hl
      omega
    rwa [h₁₁,Nat.add_sub_cancel_left] at h₁₀
  have h₁₀ : d∣m*(D-1+(L-K)*E)+l := (lift_iff (pos _ (by omega))).mp h₉
  by_cases hD : D=1
  · exact .inr hD
  have h₁₁ : 0<m := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (by rw [←hm];exact pos _ (Nat.mul_pos hq.pos hp.pos) : 0<m*a q*a p))
  have h₁₂ : 0<D-1+(L-K)*E := by unfold D Z at *;omega
  exact .inl ⟨h₁₀,Nat.le_of_dvd (by have := Nat.mul_pos h₁₁ h₁₂;omega) h₁₀⟩

#print axioms pair_mod
#print axioms pair_gap
end A211384Greedy
