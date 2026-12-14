import A211384GreedyNoGain

/-!
# Three divides the previous doubling quotient after the short case is excluded
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem three_of_multiple {E L t : ℕ} (he : 32≤E) (ht : 0<t)
    (hl : L=t*(E-1)+3) (hd : L∣9*E-6) : t=9 := by
  obtain ⟨u,hu⟩ := hd
  have hu₀ : 0<u := Nat.pos_of_mul_pos_left (show 0<L*u by omega)
  rw [hl,add_mul,mul_comm t,mul_assoc] at hu
  have h₀ : t*u≤9 := by
    by_contra! h
    have := Nat.mul_le_mul_left (E-1) (show 10≤t*u by omega)
    omega
  have h₁ : 9≤t*u := by
    by_contra! h
    have := Nat.mul_le_mul_left (E-1) (show t*u≤8 by omega)
    have := Nat.le_mul_of_pos_left u ht
    omega
  rw [show t*u=9 by omega] at hu
  have h₂ : u=1 := by omega
  rw [h₂,mul_one] at h₀ h₁
  omega

theorem force_three {K L E D : ℕ} (he : 32≤E) (he₃ : E%3=1)
    (hk : 3≤K) (hl : 3∣L) (hd : 2≤D) (hb : D≤3*E) (hd₃ : 3∣D+1)
    (h₀ : L*E+K=K*E+1+D) (h₁ : L*E∣D^2-1)
    (hs : E∣K-2 ∨ E∣K) : 3∣K := by
  rcases hs with ⟨t,ht⟩|⟨t,ht⟩
  · have ht₀ : 0<t := Nat.pos_of_mul_pos_left (show 0<E*t by omega)
    have h₂ : E∣D-1 := by
      have h := Nat.dvd_sub (dvd_add (dvd_mul_left E L) (dvd_mul_right E t))
        (dvd_mul_left E K)
      rwa [show L*E+E*t-K*E=D-1 by omega] at h
    obtain ⟨u,hu⟩ := h₂
    have h₃ : u<3 := Nat.lt_of_mul_lt_mul_left (show E*u<E*3 by omega)
    have h₄ : D=E+1 := by interval_cases u <;> omega
    rw [h₄,show (E+1)^2-1=E*(E+2) by
      rw [show (E+1)^2=E*(E+2)+1 by ring,Nat.add_sub_cancel],mul_comm L E] at h₁
    have h₅ := Nat.le_of_dvd (by omega : 0<E+2)
      (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<E) h₁)
    have h₆ : L+t=K+1 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0<E)
      rw [add_mul,add_mul,one_mul,mul_comm t]
      omega
    have h₇ : t=1 := by
      by_contra! hn
      have h₈ := Nat.mul_le_mul_left (E-1) (by omega : 2≤t)
      have ht' : (E-1)*t+t=E*t := by rw [←Nat.succ_mul,show (E-1).succ=E by omega]
      omega
    rw [h₇,mul_one] at ht
    omega
  have ht₀ : 0<t := Nat.pos_of_mul_pos_left (show 0<E*t by omega)
  have h₂ : E∣D+1 := by
    have h := Nat.dvd_sub (dvd_add (dvd_mul_left E L) (dvd_mul_right E t))
      (dvd_mul_left E K)
    rwa [show L*E+E*t-K*E=D+1 by omega] at h
  obtain ⟨u,hu⟩ := h₂
  have hu₃ := (Nat.prime_three.dvd_mul.mp (hu ▸ hd₃ : 3∣E*u)).resolve_left (by omega)
  have h₃ : u<4 := Nat.lt_of_mul_lt_mul_left (show E*u<E*4 by omega)
  have h₄ : 0<u := Nat.pos_of_mul_pos_left (show 0<E*u by omega)
  rw [show u=3 by omega] at hu
  have h₅ : L+t=K+3 := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<E)
    rw [add_mul,add_mul,mul_comm t]
    omega
  have h₆ : D^2-1=E*(9*E-6) := by
    rw [show D^2-1=(D+1)*(D-1) by simpa using Nat.pow_two_sub_pow_two D 1,
      hu,mul_assoc]
    congr 1
    omega
  rw [h₆,mul_comm L E] at h₁
  have h₇ : L=t*(E-1)+3 := by
    have ht' : t*(E-1)+t=E*t := by rw [←Nat.mul_succ,show (E-1).succ=E by omega,mul_comm]
    omega
  have h₈ := three_of_multiple he ht₀ h₇
    (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<E) h₁)
  rw [h₈] at ht
  omega

#print axioms force_three
end A211384Greedy
