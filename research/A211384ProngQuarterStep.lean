import A211384ProngQuarter

/-!
# A tiny doubling quotient forced by the short half interval
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem quarter {p q D : ℕ} (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hd : D=a q+1 ∨ D+1=3*a q)
    (hy : a (p-1)=(D+1)*(D-2)) (hP : a (p+1)=(D+1)*(D-1))
    (hz : a (p*(q-1)+(q-1))=(D-1)*a (p-1)) :
    let d := q*(q-1)
    (mult 2 d=3 ∧ a d=M d) ∨ (D+1=3*a q ∧
      ((mult 2 d=3 ∧ a d=3*M d) ∨ (mult 2 d=9 ∧ a d=M d))) := by
  intro d
  let F := a (q-1)
  let E := a q
  let P := a (2*q)
  let Q := mult 2 d
  have hf : 0<F := pos _ (by omega)
  have h₀ : E=F+1 := OMA.A211384.prime_increment q (by omega) hq
  have h₁ : 5≤D := by have := hq₀.trans (increasing.id_le q);omega
  obtain ⟨ha,hb,⟨R,hR⟩⟩ := quarter_factors hq (by omega)
  change a d=M d*R at hR
  have h₂ : 2*d=p*(q-1)+(q-1) := by
    unfold d;rw [←mul_assoc,←he,add_mul,one_mul]
  have h₃ : Q*R*M d=(D-2)*P := by
    rw [mul_assoc,mul_comm R,←hR,←mult_eq 2 d,h₂,hz,hy]
    unfold P;rw [←he,hP];ring
  have h₄ : P=(D+1)*(D-1) := by unfold P;rw [←he,hP]
  have h₅ : 2≤Q := mult_lower (Nat.mul_pos hq.pos (by omega : 0<q-1)) 2
  have h₆ : 0<P := pos _ (by omega)
  have h₇ : (Q*R*M d=F*P ∧ Q*R*M d=(F+3)*(F*E)) ∨
      (Q*R*M d=3*F*P ∧ Q*R*M d=9*(3*F+1)*(F*E)) := by
    rcases hd with he|he
    · left
      change D=E+1 at he
      rw [h₃,show D-2=F by omega,h₄,show D+1=F+3 by omega,show D-1=E by omega]
      exact ⟨rfl,by ring⟩
    right
    change D+1=3*E at he
    rw [h₃,show D-2=3*F by omega,h₄,he,show D-1=3*F+1 by omega]
    exact ⟨rfl,by ring⟩
  have h₈ (h : R=1) : a d=M d := by rw [hR,h,mul_one]
  have h₉ (hs : D=a q+1) : Q*R∣3 := by
    change D=E+1 at hs
    have hh := mul_dvd_mul (dvd_rfl : Q*R∣Q*R) ha
    have hh' := mul_dvd_mul (dvd_rfl : Q*R∣Q*R) hb
    rw [h₃,show D-2=F by omega] at hh hh'
    have h₁₀ := Nat.dvd_of_mul_dvd_mul_right h₆ hh'
    rw [h₄,show F*((D+1)*(D-1))=(F+3)*(F*E) by
      rw [show D+1=F+3 by omega,show D-1=E by omega];ring] at hh
    exact (Nat.dvd_add_right h₁₀).mp (Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hf (pos _ hq.pos)) hh)
  rcases quarter_arith hf (pos _ hq.pos) h₆ ha hb h₅ h₇ with h|h|h
  · exact .inl ⟨h.1,h₈ h.2⟩
  · refine .inr ⟨hd.resolve_left (fun hh => ?_),.inl ⟨h.1,by rw [hR,h.2,mul_comm]⟩⟩
    have hh' := h₉ hh
    rw [h.1,h.2] at hh'
    exact (by decide : ¬3*3∣3) hh'
  refine .inr ⟨hd.resolve_left (fun hh => ?_),.inr ⟨h.1,h₈ h.2⟩⟩
  have hh' := h₉ hh
  rw [h.1,h.2] at hh'
  exact (by decide : ¬9*1∣3) hh'

#print axioms quarter
end A211384Prong
