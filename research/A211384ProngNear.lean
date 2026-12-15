import A211384ProngCrowd

/-!
# The next index cannot be a prime in either small exceptional case

For r=j+2 prime, U=a(r)=F+G+1 divides the term at e−4.  In the left
interval Ht equals 20 or 35, too small. In the right interval Ht is
U−12 or U−20. The first is not divisible by 3 and the second is odd.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem near_mod {K F H G t n : ℕ}
    (hK : K*H=F+G)
    (h : F+G+1∣n) :
    (n=F*(K*F+1)+t → H*t ≡ (G+1)*(G+1+H) [MOD F+G+1]) ∧
    (n+t=K*F*(F+1) → F+G+1∣H*t+G*(G+1)) := by
  let U := F+G+1
  have h₀ : U∣K*H+1 := by rw [hK]
  have h₁ : U∣H*n := dvd_mul_of_dvd_right h H
  have h₂ : U∣F*U := dvd_mul_left ..
  constructor
  · intro hn
    have h₃ := dvd_add h₁ h₂
    have h₄ := dvd_add (dvd_mul_of_dvd_left h₀ (F*F)) (dvd_mul_left U (G+1+H))
    have h₅ : H*n + F*U + (G+1)*(G+1+H) =
        (K*H+1)*(F*F)+(G+1+H)*U+H*t := by rw [hn];unfold U;ring
    have h₆ := (h₃.modEq_zero_nat.add_right ((G+1)*(G+1+H))).symm
    rw [h₅] at h₆
    have h₇ := h₆.trans (h₄.modEq_zero_nat.add_right (H*t))
    simpa using h₇.symm
  intro hn
  have h₃ := dvd_add h₁ h₂
  have h₄ := dvd_add (dvd_mul_of_dvd_left h₀ (F*(F+1))) (dvd_mul_left U G)
  have h₅ : H*n+F*U+(H*t+G*(G+1))=(K*H+1)*(F*(F+1))+G*U := by
    rw [show H*n+F*U+(H*t+G*(G+1))=H*(n+t)+F*U+G*(G+1) by ring,hn]
    unfold U;ring
  exact (Nat.dvd_add_right h₃).mp (by rw [h₅];exact h₄)

theorem no_next_prime {p j : ℕ} (hp : p.Prime) (hj₀ : 40≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hg : a (j+1)-a j=scale p+2) (hh : scale p∣2) :
    ¬(j+2).Prime := by
  intro hq
  let H := scale p
  let F := a j
  let K := mult 2 j
  let G := H+2
  let n := (p+3)*(j-1)
  have h₀ : K*H=F+G := by
    have h := (bracket hp (by omega) hu hj hw hne hs hs').2.2.2.2
    unfold K H F G;omega
  have h₁ : F+G=a (j+1) := by have := increasing (show j<j+1 by omega);unfold F G H;omega
  have h₂ : j+2∣n := by
    unfold n
    rw [show p+3=2*(j+2) by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₃ := term_dvd h₂
  rw [OMA.A211384.prime_increment (j+2) (by omega) hq,show j+2-1=j+1 by omega,←h₁] at h₃
  obtain ⟨hl,hr⟩ := before_index (by omega : 5≤j) hj (by omega)
  obtain ⟨t,ht,ht',h⟩ := interior hp (by omega) hu hj hw hne hs hs' hl hr
  have h₄ : 0<H := (scale_eq hp (by omega) hu).1
  have h₅ : H≤2 := Nat.le_of_dvd (by decide : 0<2) hh
  have h₆ := Nat.mul_lt_mul_of_pos_right ht' h₄
  rw [mul_comm t H] at h₆
  change H*t<K*H at h₆
  have h₇ : 40≤F := hj₀.trans (increasing.id_le j)
  obtain ⟨h₈,h₉⟩ := near_mod (t:=t) h₀ h₃
  have h₁₀ : 2∣j+1 := by
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega);omega
  have h₁₁ := (show 3∣a 2 by decide).trans (term_dvd h₁₀)
  rcases h with h|h
  · have h₁₂ : n=(j-4)+p*j := by
      unfold n
      rw [Nat.mul_sub,mul_one,add_mul]
      have := Nat.le_mul_of_pos_right p (show 0<j by omega)
      omega
    have h₁₃ := increasing.add_le_nat (j-4) (p*j)
    have h₁₄ := (bracket hp (by omega) hu hj hw hne hs hs').1
    rw [←h₁₂,h₁₄,OMA.A211384.prime_increment p (by omega) hp,
      show a (p-1)=K*F by rw [hj];exact mult_eq ..] at h₁₃
    change a n=F*(K*F+1)+t at h
    have ht₀ : 36≤t := by unfold F K at *;omega
    have hc := h₈ h
    have hc₁ : (G+1)*(G+1+H)≤35 := by
      unfold G
      interval_cases H <;> decide
    have hc₂ := Nat.le_mul_of_pos_left t h₄
    have hc₃ : H*t<F+G+1 := by omega
    unfold Nat.ModEq at hc
    rw [Nat.mod_eq_of_lt hc₃,Nat.mod_eq_of_lt (show (G+1)*(G+1+H)<F+G+1 by omega)] at hc
    omega
  change a n+t=K*F*(F+1) at h
  have h₁₂ := h₉ h
  have h₁₃ : G*(G+1)≤20 := by unfold G;interval_cases H <;> decide
  have h₁₄ : H*t+G*(G+1)=F+G+1 := by
    obtain ⟨w,hw'⟩ := h₁₂
    have h₁₅ := Nat.mul_pos h₄ ht
    have h₁₆ := Nat.pos_of_mul_pos_left (by omega : 0<(F+G+1)*w)
    by_contra! h'
    have := Nat.mul_le_mul_left (F+G+1) (show 2≤w by
      by_contra! hw''
      rw [show w=1 by omega,mul_one] at hw'
      omega)
    omega
  have h₁₅ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣n by
    unfold n;exact dvd_mul_of_dvd_left (by omega) _))
  have h₁₆ : 3∣t := by
    apply (Nat.dvd_add_right h₁₅).mp
    rw [h]
    have h' := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
    rw [hj,mult_eq 2 j] at h'
    exact dvd_mul_of_dvd_left h' _
  unfold G at *
  interval_cases H <;> norm_num at h₀ h₁ h₁₄ <;> omega

#print axioms no_next_prime
end A211384Prong
