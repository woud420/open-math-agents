import A211384Multiples

/-!
# Exact equality of multipliers when the two earlier increments are small

Write A = a(m), B = a((3m−1)/2) and P = a(3m), with
P = LA = KB+1. At the preceding indices, write
a(3m−3) = G(A−δ) = H(B−τ). The identity

    HLA + KGδ = KGA + H(Kτ+1)

forces HL = KG if both error terms are below A. The multipliers
K and L are coprime, so this fixes both G and H.
-/

namespace A211384Rigidity
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research A211384Multiples
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem small_diff {A X Y U V : ℕ} (h : X*A+U=Y*A+V)
    (hu : U < A) (hv : V < A) : X=Y := by
  rcases lt_trichotomy X Y with h₁|h₁|h₁
  · have := Nat.mul_le_mul_right A (show X+1 ≤ Y by omega)
    rw [add_mul,one_mul] at this
    omega
  · exact h₁
  · have := Nat.mul_le_mul_right A (show Y+1 ≤ X by omega)
    rw [add_mul,one_mul] at this
    omega

private theorem identity {A B P G H K L δ τ : ℕ} (ha : A < B) (hP : P=L*A)
    (hK : P=K*B+1) (hG : G*(A-δ)=H*(B-τ)) (hH : H*(B-τ) < K*B)
    (hG' : 0 < G) (hL : 2 ≤ L) (hd : 1 ≤ δ) (ht : 1 ≤ τ)
    (hδ : L^2*δ ≤ A) (hτ : L^2*τ ≤ A) : G=L ∧ H=K ∧ L*δ=K*τ+1 := by
  have hs : 0 < A := lt_of_lt_of_le
    (Nat.mul_pos (pow_pos (show 0 < L by omega) 2) hd) hδ
  have hlk : K < L := by
    by_contra! hh
    have := Nat.mul_le_mul hh ha.le
    omega
  have hl : L+1 ≤ L^2 := by nlinarith
  have h₁ := (Nat.mul_le_mul_right δ hl).trans hδ
  have h₂ := (Nat.mul_le_mul_right τ hl).trans hτ
  rw [add_mul,one_mul] at h₁ h₂
  have hg : G ≤ L := by
    by_contra! hh
    have := Nat.mul_le_mul_right (A-δ) (show L+1 ≤ G by omega)
    rw [add_mul,one_mul,Nat.mul_sub] at this
    have := Nat.mul_le_mul_left L (show δ ≤ A by omega)
    omega
  have hh : H ≤ K := by
    by_contra! hh
    have := Nat.mul_le_mul_right (B-τ) (show K+1 ≤ H by omega)
    rw [add_mul,one_mul,Nat.mul_sub] at this
    have := Nat.mul_le_mul_left K (show τ ≤ B by omega)
    have := Nat.mul_le_mul_right τ hlk.le
    omega
  have h₃ : H*B + G*δ = G*A + H*τ := by
    rw [Nat.mul_sub,Nat.mul_sub] at hG
    have := Nat.mul_le_mul_left G (show δ≤A by omega)
    have := Nat.mul_le_mul_left H (show τ≤B by omega)
    omega
  have he : H*L*A+K*G*δ=K*G*A+H*(K*τ+1) := by
    calc
      _ = H*P+K*(G*δ) := by rw [hP]; ring
      _ = K*(H*B+G*δ)+H := by rw [hK]; ring
      _ = _ := by rw [h₃]; ring
  have h₄ : K*G*δ < A := by
    apply lt_of_lt_of_le _ hδ
    apply Nat.mul_lt_mul_of_pos_right _ hd
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_right hlk hG').trans_le (Nat.mul_le_mul_left _ hg)
  have h₅ : H*(K*τ+1) < A := by
    apply lt_of_lt_of_le _ hτ
    calc
      _ ≤ K*((K+1)*τ) := Nat.mul_le_mul hh (by rw [add_mul,one_mul]; omega)
      _ ≤ K*(L*τ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlk)
      _ < L*(L*τ) := Nat.mul_lt_mul_of_pos_right hlk (by positivity)
      _ = _ := by ring
  have h₆ := small_diff he h₄ h₅
  have hc : K.Coprime L := by
    apply Nat.coprime_of_dvd'
    intro p _ hpk hpl
    have h₁' := dvd_mul_of_dvd_left hpk B
    have h₂' := dvd_mul_of_dvd_left hpl A
    have h₃' : p ∣ 1 := (Nat.dvd_add_right h₁').mp (by rwa [← hK,hP])
    exact h₃'
  have hlg : L ∣ G := hc.symm.dvd_of_dvd_mul_left (h₆ ▸ dvd_mul_left ..)
  have hgl : G=L := le_antisymm hg (Nat.le_of_dvd hG' hlg)
  rw [hgl] at h₆ he
  have hhk : H=K := Nat.eq_of_mul_eq_mul_right (by omega) h₆
  rw [hhk] at he
  have hk : 0<K := by
    by_contra! h
    rw [show K=0 by omega,zero_mul] at hH
    omega
  exact ⟨hgl,hhk,Nat.eq_of_mul_eq_mul_left hk (by rw [← mul_assoc]; omega)⟩


/-- A short multiplier forces the two previous multiplier equalities
simultaneously. No primality assumptions on these indices are required. -/
theorem rigidity {m L : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hu : a (3*m)=a (3*m-1)+1) (hP : a (3*m)=L*a m)
    (hδ₂ : 2 ≤ a m-a (m-1)) (hd : L^2*(a m-a (m-1)) ≤ a m)
    (ht : L^2*(a ((3*m-1)/2)-a ((3*m-1)/2-1)) ≤ a m) :
    let b := (3*m-1)/2
    let δ := a m-a (m-1)
    let τ := a b-a (b-1)
    ∃ K : ℕ, 1 < K ∧ K < L ∧ a (3*m-1) = K*a b ∧ a (3*m-3) = K*a (b-1) ∧
      a (3*m-3)=L*a (m-1) ∧ L*δ=K*τ+1 ∧ δ < τ := by
  obtain ⟨d,hd'⟩ := ho
  let b := (3*m-1)/2
  let δ := a m-a (m-1)
  let τ := a b-a (b-1)
  have hb : 3*m-1=2*b := by unfold b; omega
  have hb' : 3*m-3=2*(b-1) := by omega
  obtain ⟨K,hK⟩ := term_dvd (show b ∣ 3*m-1 by rw [hb]; exact dvd_mul_left ..)
  obtain ⟨G,hG⟩ := term_dvd (show m-1 ∣ 3*m-3 from ⟨3,by omega⟩)
  obtain ⟨H,hH⟩ := term_dvd (show b-1 ∣ 3*m-3 by rw [hb']; exact dvd_mul_left ..)
  rw [mul_comm (a b)] at hK
  rw [mul_comm (a (m-1))] at hG
  rw [mul_comm (a (b-1))] at hH
  have h₁ := A211384Prefix.increasing (show m-1 < m by omega)
  have h₂ := A211384Prefix.increasing (show b-1 < b by omega)
  have h₃ := A211384Prefix.increasing (show 3*m-3 < 3*m-1 by omega)
  have h₄ := A211384Prefix.increasing (show b < 3*m-1 by omega)
  have h₅ := A211384Prefix.increasing (show m < b by omega)
  have hk : 1 < K := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a b) hn
    rw [one_mul] at this
    omega
  have hkl : K < L := by
    by_contra! hn
    have := Nat.mul_le_mul hn h₅.le
    omega
  have hg : 0 < G := Nat.pos_of_mul_pos_right (show 0 < G*a (m-1) by
    rw [← hG]; exact positive _ (by omega))
  have hδ : a m-δ=a (m-1) := Nat.sub_sub_self h₁.le
  have hτ : a b-τ=a (b-1) := Nat.sub_sub_self h₂.le
  obtain ⟨hgl,hhk,he⟩ := identity h₅ hP (hu.trans (congrArg (·+1) hK))
    (show G*(a m-δ)=H*(a b-τ) by rw [hδ,hτ,← hG,← hH])
    (by rw [hτ,← hH,← hK]; exact h₃) hg (by omega)
    (Nat.sub_pos_of_lt h₁) (Nat.sub_pos_of_lt h₂) hd ht
  rw [hhk] at hH
  rw [hgl] at hG
  refine ⟨K,hk,hkl,hK,hH,hG,he,?_⟩
  change δ < τ
  have hδ' : 2 ≤ δ := hδ₂
  have hτ' : 1 ≤ τ := Nat.sub_pos_of_lt h₂
  by_contra! h
  have hx := Nat.mul_le_mul_right δ (show K+1 ≤ L by omega)
  have hy := Nat.mul_le_mul_left K h
  rw [add_mul,one_mul] at hx
  omega


private theorem bridge {X A P L δ τ : ℕ} (hx : 0 < X) (hd : 8 ≤ δ)
    (ha : δ*X^2 ≤ A) (hp : P=L*A) (h : P ≤ 4*X^3) (ht : 16*τ ≤ δ^3) :
    L^2*δ ≤ A ∧ L^2*τ ≤ A := by
  have h₁ : L*δ ≤ 4*X := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hx 2)
    calc
      _ = L*(δ*X^2) := by ring
      _ ≤ L*A := Nat.mul_le_mul_left _ ha
      _ ≤ 4*X^3 := hp ▸ h
      _ = _ := by ring
  have h₂ : L^2*δ^2 ≤ 16*X^2 := by
    rw [← mul_pow,show 16*X^2=(4*X)^2 by ring]
    exact Nat.pow_le_pow_left h₁ _
  have aux (y : ℕ) (hy : 16*y ≤ δ^3) : L^2*y ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0<δ by omega) 2)
    calc
      _ = L^2*δ^2*y := by ring
      _ ≤ 16*X^2*y := Nat.mul_le_mul_right _ h₂
      _ = 16*y*X^2 := by ring
      _ ≤ δ^3*X^2 := Nat.mul_le_mul_right _ hy
      _ = δ*X^2*δ^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  exact ⟨aux δ (by rw [show δ^3=δ^2*δ by ring]; exact Nat.mul_le_mul_right _ (by nlinarith)),aux τ ht⟩


/-- At a square, a failure of the cubic bound from the prime midpoint
case forces a large intermediate increment or an exact plateau. -/
theorem square_alternative {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (3*p^2)=a (3*p^2-1)+1)
    (hv : IsPrimePow (a (3*p^2)))
    (hsmall : a (3*p^2) < 8*(a p)^3) :
    let b := (3*p^2-1)/2
    let δ := a (p^2)-a (p^2-1)
    let τ := a b-a (b-1)
    δ^3 < 16*τ ∨
    ∃ K L : ℕ, 1 < K ∧ K < L ∧ a (3*p^2) = L*a (p^2) ∧
      a (3*p^2-1) = K*a b ∧ a (3*p^2-3) = K*a (b-1) ∧
      a (3*p^2-3)=L*a (p^2-1) ∧ L*δ=K*τ+1 ∧ δ < τ := by
  have hm : 3 ≤ p^2 := by nlinarith
  have ho : Odd (p^2) := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨v,hv'⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hv
  have hA : a (p^2) ∣ 2^v := by rw [hv']; exact term_dvd (dvd_mul_left ..)
  have hX : a p ∣ 2^v := (term_dvd (dvd_pow_self p (by decide : 2≠0))).trans hA
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hX
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hA
  have ht' : 1 < t := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    omega
  obtain ⟨r,hr,_,hs',_,he⟩ := square hp hp5 ht' ht hs
  let b := (3*p^2-1)/2
  let δ := a (p^2)-a (p^2-1)
  let τ := a b-a (b-1)
  by_cases h : δ^3 < 16*τ
  · exact Or.inl h
  right
  have hδ : δ=2^r := by
    unfold δ
    rw [hs,he,Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le (by omega)]
    exact Nat.sub_sub_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 8 ≤ δ := by rw [hδ]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have ha : δ*(a p)^2 ≤ a (p^2) := by
    rw [hδ,hs,ht,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨L,hL⟩ := term_dvd (show p^2 ∣ 3*p^2 from dvd_mul_left ..)
  rw [mul_comm (a (p^2))] at hL
  have hlo : a (3*p^2) ≤ 4*(a p)^3 := by
    rw [← hv',ht,show (8:ℕ)=2^3 by decide,← pow_mul,← pow_add] at hsmall
    have hv₀ := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hsmall
    rw [← hv',ht,show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨ha',hb'⟩ := bridge (positive p hp.pos) hd ha hL hlo (le_of_not_gt h)
  obtain ⟨K,hk,hkl,he⟩ := rigidity hm ho hu hL (le_trans (by decide : 2 ≤ 8) hd) ha' hb'
  exact ⟨K,L,hk,hkl,hL,he⟩

end A211384Rigidity
