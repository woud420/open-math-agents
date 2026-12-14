import A211384GreedyDouble

/-!
# The exact gap one step before the smaller product
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem offset_gap {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p+1=2*q)
    (hq₀ : 3≤q) (hsmall : m≤a (q-1)) (hm : a (q*p)=m*a q*a p) :
    let K := mult 2 (q-1)
    let F := a (q-1)
    let E := a q
    let g := a (q*p)-a (q*p-1)
    ∃ l, g=m+F*l ∧ l<m*(K*E+1) ∧
      a (q*p-1)=F*(m*(K*E+1)-l) ∧ missing (a (p+2)) F∣m*(K*E+1)-l := by
  intro K F E g
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  have h₂ : a p=K*F+1 := by rw [h₀,show p-1=2*(q-1) by omega,mult_eq]
  have h₃ : q*p-1=(q-1)*(p+2) := by
    rw [Nat.sub_mul,one_mul,mul_add]
    omega
  obtain ⟨b,hb⟩ := term_dvd (show q-1∣q*p-1 by rw [h₃];exact dvd_mul_right ..)
  have h₄ : a (q*p)=m+F*(m*(K*E+1)) := by
    rw [hm,h₂,show a q=E from rfl,show E=F+1 from h₁];ring
  have h₅ : 0<m := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (by rw [←hm];exact pos _ (Nat.mul_pos hq.pos hp.pos) : 0<m*a q*a p))
  have h₆ := increasing (show q*p-1<q*p by have := Nat.mul_pos hq.pos hp.pos;omega)
  have hpq : 2≤q*p := by nlinarith
  have h₇ : 0<b := Nat.pos_of_mul_pos_left (by rw [←hb];exact pos _ (by omega))
  have h₈ : b≤m*(K*E+1) := by
    by_contra! h
    have h₉ := Nat.mul_le_mul_left F (show m*(K*E+1)+1≤b by omega)
    rw [mul_add,mul_one] at h₉
    change a (q*p-1)=F*b at hb
    change m≤F at hsmall
    omega
  let l := m*(K*E+1)-b
  have h₉ : m*(K*E+1)=b+l := (Nat.add_sub_of_le h₈).symm
  rw [h₉,mul_add] at h₄
  change a (q*p-1)=F*b at hb
  refine ⟨l,by unfold g;omega,by omega,by rw [h₉,Nat.add_sub_cancel];exact hb,?_⟩
  rw [h₉,Nat.add_sub_cancel,←lift_iff (pos _ (by omega)),←hb]
  exact term_dvd (by rw [h₃];exact dvd_mul_left ..)

#print axioms offset_gap
end A211384Greedy
