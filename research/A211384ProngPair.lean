import A211384ProngThreeSteps

/-!
# The two doubling quotients when j+1 is prime

For a nonflat small rise let F=a(j), K=a(2j)/F and L=a(2j+2)/a(j+1).
At a prime j+1, the adjacent quotient L is K or K+1.
The second case forces K+1 to divide both F and 2(H+1).
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

private theorem arithmetic {K L H F : ℕ} (hf : 25≤F) (hh : 0<H)
    (hk : 2≤K) (hl : 3∣L) (hf' : 3∣F)
    (h : K*H=F+H+2) (hd : L∣K*F)
    (h₀ : K*F+1<L*(F+1))
    (h₁ : L*(F+1)≤K*F+1+3*(F+1)) :
    L=K ∨ (L=K+1 ∧ L∣F ∧ L∣2*(H+1) ∧ K≤2*H+1) := by
  have h₂ : K%3≠1 := by
    intro he
    have h₃ : 3∣K-1 := by omega
    have h₄ := dvd_mul_of_dvd_left h₃ H
    rw [Nat.sub_mul,one_mul] at h₄
    omega
  have h₃ : K≤L := by
    by_contra! hn
    have h₄ := Nat.mul_le_mul_right (F+1) (show L+1≤K by omega)
    rw [add_mul,one_mul,mul_add K,mul_one] at h₄
    have h₅ : K≤F+3 := by
      have h₆ := Nat.mul_le_mul_left (K-1) (show 1≤H by omega)
      rw [mul_one,Nat.sub_mul,one_mul] at h₆
      omega
    have h₆ := Nat.mul_le_mul_right (F+1) (show L+2≤K by omega)
    rw [add_mul,mul_add K,mul_one] at h₆
    omega
  have h₄ : L≤K+2 := by
    by_contra! hn
    have h₅ := Nat.mul_le_mul_right (F+1) (show K+3≤L by omega)
    rw [add_mul,mul_add K,mul_one] at h₅
    omega
  by_cases h₅ : L=K
  · exact .inl h₅
  have h₆ : L=K+1 := by omega
  have h₇ : L∣F := by
    have h₈ := dvd_mul_right L F
    rw [h₆,add_mul,one_mul] at h₈
    rw [h₆] at hd ⊢
    exact (Nat.dvd_add_right hd).mp h₈
  have h₈ := dvd_mul_right L H
  rw [show L*H=F+2*(H+1) by rw [h₆,add_mul,one_mul];omega] at h₈
  have h₉ := (Nat.dvd_add_right h₇).mp h₈
  have h₁₀ := Nat.le_of_dvd (by omega : 0<2*(H+1)) h₉
  exact .inr ⟨h₆,h₇,h₉,by omega⟩

theorem pair {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hq : (j+1).Prime) :
    let K := mult 2 j
    let L := mult 2 (j+1)
    let H := scale p
    L=K ∨ (L=K+1 ∧ L∣a j ∧ L∣2*(H+1) ∧ K≤2*H+1) := by
  intro K L H
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := OMA.A211384.prime_increment (j+1) (by omega) hq
  rw [Nat.add_sub_cancel] at h₁
  have h₂ : a (p-1)=K*a j := by rw [hj];exact mult_eq ..
  have h₃ : a (p+1)=L*(a j+1) := by
    rw [←h₁,show p+1=2*(j+1) by omega];exact mult_eq ..
  obtain ⟨_,hy,_,_,hk⟩ := bracket hp (by omega) hu hj hw hne hs hs'
  have h₄ := term_dvd (show p+1∣p*j+j from ⟨j,by ring⟩)
  rw [h₃,hy,h₂] at h₄
  have h₅ := Nat.dvd_of_mul_dvd_mul_right (by omega : 0<a j+1) h₄
  have h₆ : 2∣j := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega);omega
  have h₇ := (show 3∣a 2 by decide).trans (term_dvd h₆)
  have h₈ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel] at h₈
  have h₉ : M (p+1)≤3*(a j+1) := by rw [←h₁,show p+1=2*(j+1) by omega];exact twice_modulus hq
  have h₁₀ := increasing (show p<p+1 by omega)
  exact arithmetic (hj₀.trans (increasing.id_le _)) (scale_eq hp (by omega) hu).1
    (mult_lower (by omega) _) (prime_multiple hq (by omega)) h₇ hk h₅ (by omega) (by omega)

#print axioms pair
end A211384Prong
