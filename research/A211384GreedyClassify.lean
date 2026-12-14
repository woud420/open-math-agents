import A211384GreedyGapSquare

/-!
# Classification with a factor of three and unrestricted half-index term
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem exact_options {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 5≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hd : q-1∣d) (hd' : d∣p^2-1) (h₃ : 3∣a d/a (q-1)) :
    let K := mult 2 (q-1)
    let L := mult 2 q
    let E := a q
    let D := a (p+1)-a p
    D^2=a (p+1)+1 ∧
      ((K=E+2 ∧ L=K ∧ D=E+1) ∨
       (K=L+3 ∧ (2*D-E)^2+8*E=13*E^2+4) ∨
       (K=9*E ∧ L+6=9*E ∧ D+1=3*E)) := by
  intro K L E D
  obtain ⟨h₀,h₁⟩ := gain_exact hp hq (by omega) he hu ha hd hd' h₃
  have h₂ := exact_band hp hq (by omega) he hu ha h₀
  have h₄ := increasing (show p<p+1 by omega)
  have h₅ : a (p+1)=L*E := by rw [he];exact mult_eq ..
  have h₆ : a (p-1)=K*a (q-1) := by rw [show p-1=2*(q-1) by omega];exact mult_eq ..
  have h₇ : a p+K=K*E+1 := by
    unfold E
    rw [OMA.A211384.prime_increment p (by omega) hp,h₆,
      OMA.A211384.prime_increment q (by omega) hq]
    ring
  have h₈ : a p+D=a (p+1) := Nat.add_sub_of_le h₄.le
  have h₉ : L*E+K=K*E+1+D := by omega
  rcases h₂ with ⟨he',he'',h₂⟩|h₂
  · have h₁₀ : L=K := he''
    have h₁₁ : K=E+2 := he'
    rw [h₁₀] at h₉
    have h₁₂ : D=E+1 := by omega
    exact ⟨by rw [h₁₂,h₂],.inl ⟨h₁₁,h₁₀,h₁₂⟩⟩
  have h₁₀ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel,he] at h₁₀
  have h₁₁ := h₁₀.trans (twice_modulus hq)
  rw [←he] at h₁₁
  change D≤3*E at h₁₁
  change 3*E+3≤K at h₂
  have h₁₂ : L<K := by
    by_contra! h
    have := Nat.mul_le_mul_right E h
    omega
  have h₁₃ : L*E∣D^2-1 := by
    have h₁₄ := term_dvd (show p+1∣p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
    have h₁₅ := hu.2.2.2.2
    rw [ha] at h₁₅
    have h₁₆ : D^2+a (p+1)*(2*a p)=a p^2+a (p+1)^2 := by rw [←h₈];ring
    have h₁₇ := dvd_add h₁₄ (dvd_pow_self (a (p+1)) (by decide : 2≠0))
    have h₁₈ := Nat.dvd_sub h₁₇ (dvd_mul_right (a (p+1)) (2*a p))
    rw [←h₅]
    rwa [show a (p^2-1)+a (p+1)^2-a (p+1)*(2*a p)=D^2-1 by omega] at h₁₈
  have h₁₄ : 4≤E := (show 4≤q by omega).trans (increasing.id_le q)
  have h₁₅ : 2≤D := by
    by_contra! h
    have h₁₆ : D=1 := by omega
    have h₁₇ := (show 3∣a 2 by decide).trans
      (term_dvd (show 2∣p+1 from ⟨q,by omega⟩))
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
    have h₁₈ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
    have h₁₉ := OMA.A211384.prime_increment p (by omega) hp
    omega
  obtain ⟨ha',hb'⟩ := drop_cases h₁₄ h₁₅ h₁₁ h₉ h₁₂ h₀ h₁ h₁₃
  exact ⟨by rw [h₅];exact ha',.inr hb'⟩

#print axioms exact_options
end A211384Greedy
