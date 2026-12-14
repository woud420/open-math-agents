import A211384GreedyCollapse

/-!
# A gap in the large doubling quotient at an exact square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem equal_band {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (he : p+1=2*q) (h₃ : 3∣mult 2 (q-1)) (hK : mult 2 (q-1)≤3*a q+1) :
    mult 2 (q-1)=mult 2 q := by
  let K := mult 2 (q-1)
  let L := mult 2 q
  have h₀ : a (p-1)=K*a (q-1) := by rw [show p-1=2*(q-1) by omega];exact mult_eq ..
  have h₁ : a (p+1)=L*a q := by rw [he];exact mult_eq ..
  have h₂ := OMA.A211384.prime_increment p (by omega) hp
  have h₄ := OMA.A211384.prime_increment q hq₀ hq
  have h₅ : a p+K=K*a q+1 := by rw [h₂,h₀,h₄];ring
  have h₆ := increasing (show p<p+1 by omega)
  have h₇ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel,he] at h₇
  have h₈ := h₇.trans (twice_modulus hq)
  rw [←he] at h₈
  have h₉ : 2≤K := mult_lower (by omega) _
  have h₁₀ := prime_multiple hq hq₀
  change 3∣L at h₁₀
  change 3∣K at h₃
  change K≤3*a q+1 at hK
  rcases lt_trichotomy K L with h|h|h
  · have hs := Nat.mul_le_mul_right (a q) (by omega : K+3≤L)
    rw [add_mul] at hs
    omega
  · exact h
  have hs := Nat.mul_le_mul_right (a q) (by omega : L+3≤K)
  rw [add_mul] at hs
  omega

theorem one_scale {p : ℕ} (hp : p.Prime) (hp₀ : 3≤p) (hu : Bad (p^2))
    (ha : a (p^2)=a p^2) : scale p=1 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos (p-1) (by omega)) (pos p hp.pos))
  have h₀ := hu.2.2.2.2
  have h₁ := OMA.A211384.prime_increment p hp₀ hp
  rw [ha,(scale_eq hp hp₀ hu).2,h₁] at h₀
  rw [h₁]
  nlinarith only [h₀]

theorem exact_band {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (h₃ : 3∣mult 2 (q-1)) :
    let K := mult 2 (q-1)
    let E := a q
    (K=E+2 ∧ mult 2 q=K ∧ a (p+1)+1=(E+1)^2) ∨ 3*E+3≤K := by
  intro K E
  have h₀ : 2≤K := mult_lower (by omega) _
  obtain ⟨m,hm⟩ := hq.odd_of_ne_two (by omega)
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  have h₂ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣q-1 by omega))
  have h₄ : E%3=1 := by unfold E;omega
  change 3∣K at h₃
  by_cases hs : 3*E+3≤K
  · exact .inr hs
  have h₅ := equal_band hp hq hq₀ he h₃ (by change K≤3*E+1;omega)
  have h₆ := (collapsed hp hq hq₀ he hu h₅).1
  rw [one_scale hp (by omega) hu ha,mul_one] at h₆
  obtain ⟨u,hu'⟩ := h₆
  change K-1-1=E*u at hu'
  have h₇ : u<3 := by
    by_contra! h
    have := Nat.mul_le_mul_left E h
    omega
  have h₈ : K=E+2 := by interval_cases u <;> omega
  refine .inl ⟨h₈,h₅.symm,?_⟩
  unfold K at h₈
  rw [he,mult_eq 2 q,←h₅,h₈]
  unfold E
  ring

#print axioms exact_band
end A211384Greedy
