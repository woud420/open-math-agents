import A211384Multiples

/-!
# A lower bound using the multiplier immediately before 3m

Take A = a(m), P = a(3m), B = a((3m−1)/2), and let δ and τ be the
increments at m and (3m−1)/2. Write P = LA = KB+1, a(3m−3) = H(B−τ).
Modulo A−δ, multiplication by H gives H(Lδ−Kτ−1) ≡ 0.
When τ ≤ δ and Lδ ≤ A, strict growth forces H ≤ K < L, so the
quantity on the left is positive. Bounding the resulting quadratic
in K gives (Lδ)² > 4τ(A−δ).
-/

namespace A211384Multiplier
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research A211384Multiples
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem multiplier {A P B K H L δ τ : ℕ} (hP : P=L*A) (hK : P=K*B+1)
    (hH : H*(B-τ) < K*B) (hH' : 0 < H) (hdiv : A-δ ∣ H*(B-τ))
    (hδ : 2 ≤ δ) (hδ' : δ < A) (hτ : τ ≤ δ) (hB : A < B) (hL : L*δ ≤ A) :
    4*τ*(A-δ) < (L*δ)^2 := by
  have hkl : K < L := by
    by_contra! h
    have := Nat.mul_le_mul h hB.le
    omega
  have hkb := Nat.mul_le_mul (show K+1 ≤ L by omega) hτ
  rw [Nat.add_mul,one_mul] at hkb
  have hhk : H ≤ K := by
    by_contra! hh
    have := Nat.mul_le_mul_right (B-τ) (show K+1 ≤ H by omega)
    rw [Nat.add_mul,one_mul,Nat.mul_sub] at this
    let h' := Nat.mul_le_mul_left K (show τ ≤ B by omega)
    omega
  have hlt : K*τ+1 < L*δ := by
    have h := Nat.mul_le_mul_right δ (show K+1 ≤ L by omega)
    rw [Nat.add_mul,one_mul] at h
    have := Nat.mul_le_mul_left K hτ
    omega
  have hd : A-δ ∣ H*(L*δ-(K*τ+1)) := by
    have h₁ := dvd_mul_of_dvd_left hdiv K
    have h₂ := dvd_mul_of_dvd_right (dvd_mul_left (A-δ) L) H
    have h₃ : H*(B-τ)*K = H*(L*(A-δ)) + H*(L*δ-(K*τ+1)) := by
      rw [← mul_assoc H L (A-δ),mul_right_comm H (B-τ) K]
      have h' : K*(B-τ)=L*(A-δ)+(L*δ-(K*τ+1)) := by
        rw [Nat.mul_sub,Nat.mul_sub]
        have := Nat.mul_le_mul_left K (show τ ≤ B by omega)
        have := Nat.mul_le_mul_left L hδ'.le
        omega
      rw [mul_assoc,h',mul_add,← mul_assoc H L]
    exact (Nat.dvd_add_right h₂).mp (h₃ ▸ h₁)
  have hm := Nat.le_of_dvd (Nat.mul_pos hH' (Nat.sub_pos_of_lt hlt)) hd
  have hn := hm.trans (Nat.mul_le_mul_right _ hhk)
  let U := L*δ-(K*τ+1)
  have he : L*δ = U+K*τ+1 := by unfold U; omega
  calc
    _ ≤ 4*τ*(K*U) := Nat.mul_le_mul_left _ hn
    _ ≤ (U+K*τ)^2 := by nlinarith [sq_nonneg ((U:ℤ)-(K:ℤ)*τ)]
    _ < (L*δ)^2 := Nat.pow_lt_pow_left (by omega) (by decide)


/-- When the intermediate increment is at most that at m, the multiplier
P/A must bridge the square root of a(m−1) even before using its primality. -/
theorem local_bound {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hu : a (3*m)=a (3*m-1)+1)
    (hd : 2 ≤ a m-a (m-1))
    (ht : a ((3*m-1)/2)-a ((3*m-1)/2-1) ≤ a m-a (m-1)) :
    let A := a m
    let P := a (3*m)
    let δ := A-a (m-1)
    let τ := a ((3*m-1)/2)-a ((3*m-1)/2-1)
    4*τ*a (m-1)*A^2 < (P*δ)^2 := by
  obtain ⟨d,hd'⟩ := ho
  let A := a m
  let P := a (3*m)
  let b := (3*m-1)/2
  let B := a b
  let δ := A-a (m-1)
  let τ := B-a (b-1)
  change 2 ≤ δ at hd
  change τ ≤ δ at ht
  change 4*τ*a (m-1)*A^2 < (P*δ)^2
  have hb' : 3*m-1=2*b := by unfold b; omega
  have hB : A < B := A211384Prefix.increasing (show m < b by omega)
  have hB' : B-τ = a (b-1) :=
    Nat.sub_sub_self (A211384Prefix.increasing (show b-1 < b by omega)).le
  have hδ : δ < A := Nat.sub_lt (positive m (by omega)) (positive _ (by omega))
  have hδ' : A-δ = a (m-1) :=
    Nat.sub_sub_self (A211384Prefix.increasing (show m-1 < m by omega)).le
  obtain ⟨L,hL⟩ := term_dvd (show m ∣ 3*m from dvd_mul_left ..)
  have hP : P=L*A := hL.trans (mul_comm ..)
  obtain ⟨K,hK⟩ := term_dvd (show b ∣ 2*b from dvd_mul_left ..)
  rw [mul_comm (a b) K] at hK
  have hK' : P=K*B+1 := by unfold P B; rw [hu,hb',hK]
  obtain ⟨H,hH⟩ := term_dvd (show b-1 ∣ 2*b-2 from ⟨2, by omega⟩)
  rw [mul_comm (a (b-1)) H] at hH
  have hH' : A-δ ∣ H*(B-τ) := by
    rw [hδ',hB',← hH]
    exact term_dvd ⟨3,by omega⟩
  have hi : H*(B-τ) < K*B := by
    rw [hB',← hH,show K*B=a (2*b) from hK.symm]
    exact A211384Prefix.increasing (by omega)
  have hh : 0 < H := Nat.pos_of_mul_pos_right (show 0 < H*a (b-1) by
    rw [← hH]; exact positive _ (by omega))
  rw [hP,mul_right_comm L A δ,mul_pow,← hδ']
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (show 0 < A by omega) 2)
  by_cases h : L*δ ≤ A
  · exact multiplier hP hK' hi hh hH' hd hδ ht hB h
  have h₁ : τ+(A-δ) ≤ A := by omega
  calc
    _ ≤ (τ+(A-δ))^2 := by nlinarith [sq_nonneg ((τ:ℤ)-((A-δ:ℕ):ℤ))]
    _ < _ := Nat.pow_lt_pow_left (by omega) (by decide)


private theorem indices {p t r s : ℕ} (hp : 1 < t) (ha : a p=2^t)
    (hs : a (p^2)=2^s) (hr : 3 ≤ r) (ht : 2*t+r ≤ s)
    (he : a (p^2-1)=2^r*(2^(s-r)-1)) :
    let X := a p
    let A := a (p^2)
    let δ := A-a (p^2-1)
    8 ≤ δ ∧ δ*X^2 ≤ A ∧ 4*X^2 ≤ a (p^2-1) := by
  have hδ : a (p^2) = a (p^2-1) + 2^r := by
    rw [hs,he,Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le (by omega)]
    exact (Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (by omega))).symm
  have hd : 8 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hb : 2^r*(a p)^2 ≤ a (p^2) := by
    rw [hs,ha,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : 2 ≤ (a p)^2 := by
    rw [ha,← pow_mul]
    exact Nat.one_lt_two_pow (by omega)
  have hh : 4*(a p)^2 ≤ a (p^2-1) := by
    have h₁ := Nat.mul_le_mul_left (2^r) hl
    have h₂ := Nat.mul_le_mul_right ((a p)^2) hd
    omega
  simp only [show a (p^2)-a (p^2-1) = 2^r by omega]
  exact ⟨hd,hb,hh⟩

private theorem round {X A Y P δ τ t v : ℕ} (hX : X=2^t) (hP : P=2^v)
    (ht : 1 ≤ τ) (ha : δ*X^2 ≤ A) (hy : 4*X^2 ≤ Y)
    (hb : 4*τ*Y*A^2 < (P*δ)^2) :
    8*X^3 ≤ P := by
  have hp : 4*X^3 < P := by
    by_contra! h
    have hlo : (P*δ)^2 ≤ 4*τ*Y*A^2 := by
      calc
        _ ≤ ((4*X^3)*δ)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _
        _ = 4*1*(4*X^2)*(δ*X^2)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hy)
          (Nat.pow_le_pow_left ha _)
    exact hb.not_ge hlo
  rw [hX,hP,show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add] at hp
  have hle := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hp
  rw [hX,hP,show (8:ℕ)=2^3 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- At a square, the lower bound becomes cubic in the smaller prime's
term as long as the intermediate increment remains small. -/
theorem square_triple {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (3*p^2)=a (3*p^2-1)+1)
    (hv : IsPrimePow (a (3*p^2)))
    (hτ : a ((3*p^2-1)/2)-a ((3*p^2-1)/2-1) ≤ a (p^2)-a (p^2-1)) :
    8*(a p)^3 ≤ a (3*p^2) := by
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
  obtain ⟨hd,ha,hy⟩ := indices ht' ht hs hr hs' he
  have h₁ := local_bound hm ho hu (by omega) hτ
  have h₂ := A211384Prefix.increasing (show (3*p^2-1)/2-1 < (3*p^2-1)/2 by omega)
  exact round ht hv'.symm (by omega) ha hy h₁


/-- In particular the cubic lower bound holds whenever the intermediate
index is prime. -/
theorem prime_case {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (3*p^2)=a (3*p^2-1)+1)
    (hv : IsPrimePow (a (3*p^2))) (hb : ((3*p^2-1)/2).Prime) :
    8*(a p)^3 ≤ a (3*p^2) := by
  apply square_triple hp hp5 hu hv
  have hp' : 3 ≤ p^2 := by nlinarith
  rw [OMA.A211384.prime_increment _ (by omega) hb]
  have := A211384Prefix.increasing (show p^2-1 < p^2 by omega)
  omega

end A211384Multiplier
