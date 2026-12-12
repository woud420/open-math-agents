import A211384SquarePeriod

/-!
# The exact multiplier case requires a large odd increment

In the low square case, write X = a(p), P = a(3p²), P = 2^ℓ X².
For the exact multiplier plateau the identities Kτ+1 = 2^ℓ and
K(B−τ) = 2^ℓ (X²−1) hold. But X−1 divides B−τ already. Cancelling
shows that K divides X+1. In particular 2^t ≡ −1 modulo K, so the
order of two must be even and 2^(ℓ/2) forces τ to be large.
-/

namespace A211384SquarePlateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
open A211384SquarePeriod A211384Rigidity
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem cancel {X T K τ B : ℕ} (hx : 1 < X) (hk : T=K*τ+1)
    (hb : K*B=T*(X^2-1)) (hd : X-1 ∣ B) : K ∣ X+1 := by
  obtain ⟨D,hD⟩ := hd
  have h₁ : K*D=T*(X+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hx)
    calc
      _ = K*B := by rw [hD]; ring
      _ = T*((X-1)*(X+1)) := by rw [hb,Nat.sub_mul,one_mul,mul_add,mul_one,← sq]; congr 1; omega
      _ = _ := by ring
  rw [hk,add_mul,one_mul] at h₁
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right K τ) (X+1))).mp
    (h₁ ▸ dvd_mul_right ..)

private theorem half {K ℓ t τ : ℕ} (hk : 1 < K) (hl : 0 < ℓ) (ht : 0 < t)
    (hp : 2^ℓ=K*τ+1) (hx : K ∣ 2^t+1) :
    ¬ ℓ ∣ t ∧ (K-1)^2 ≤ 2^ℓ ∧ K ≤ τ+2 := by
  have h₂ : K ∣ 2^ℓ-1 := by rw [hp,Nat.add_sub_cancel]; exact dvd_mul_right ..
  have hc : Nat.Coprime K 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    have h := hd.trans hx
    have h₁ := dvd_pow_self 2 ht.ne'
    omega
  have hx' : ¬ K ∣ 2^t-1 := by
    intro h
    have h₁ := dvd_pow_self 2 ht.ne'
    have h₂ : 0 < (2:ℕ)^t := by positivity
    have h₃ : K ∣ 2 := (show 2=(2^t+1)-(2^t-1) by omega) ▸ Nat.dvd_sub hx h
    have h₄ : K ∣ 1 := hc.dvd_of_dvd_mul_right (show K ∣ 1*2 by simpa using h₃)
    exact hk.ne' (Nat.eq_one_of_dvd_one h₄)
  have helper {c : ℕ} (hkc : K ∣ 2^c-1) (h : c ∣ t) : K ∣ 2^t-1 := by
    have hmod : 2^c ≡ 1 [MOD K] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _
      (by decide : 0<2))).mpr hkc).symm
    obtain ⟨n,rfl⟩ := h
    have hpow := hmod.pow n
    rw [← pow_mul,one_pow] at hpow
    exact hpow.symm.dvd'
  have hnt : ¬ℓ ∣ t := fun h => hx' (helper h₂ h)
  have h₃ : K ∣ 2^(2*t)-1 := by
    rw [mul_comm 2 t,pow_mul,show (2^t)^2-1=(2^t+1)*(2^t-1) by
      rw [Nat.mul_sub,mul_one,add_mul,one_mul,← sq]; omega]
    exact dvd_mul_of_dvd_left hx _
  let g := Nat.gcd ℓ (2*t)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hl
  have hgl : g ∣ ℓ := Nat.gcd_dvd_left ..
  have hgt : g ∣ 2*t := Nat.gcd_dvd_right ..
  have hkg : K ∣ 2^g-1 := by
    unfold g
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd h₂ h₃
  have hgb : ¬g ∣ t := fun h => hx' (helper hkg h)
  have hr : t%g+t%g=g := by
    have h : (t%g+t%g)%g=0 := by rw [← Nat.add_mod,← two_mul]; exact Nat.mod_eq_zero_of_dvd hgt
    have h₁ := Nat.mod_lt t hg
    have h₂ : t%g ≠ 0 := fun h => hgb (Nat.dvd_of_mod_eq_zero h)
    have hge : g≤t%g+t%g := by
      by_contra! h'
      rw [Nat.mod_eq_of_lt h'] at h
      omega
    rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hmod : 2^g ≡ 1 [MOD K] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _
    (by decide : 0<2))).mpr hkg).symm
  have hr' : 2^t ≡ 2^(t%g) [MOD K] := by
    calc
      _ = (2^g)^(t/g)*2^(t%g) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
      _ ≡ 1^(t/g)*2^(t%g) [MOD K] := (hmod.pow _).mul_right _
      _ = _ := by simp
  have hkd : K ∣ 2^(t%g)+1 := (hr'.add_right 1).dvd_iff dvd_rfl |>.mp hx
  have hle : K-1 ≤ 2^(t%g) := by
    have := Nat.le_of_dvd (show 0 < (2:ℕ)^(t%g)+1 by positivity) hkd
    omega
  have hh : (K-1)^2 ≤ 2^ℓ := by
    calc
      _ ≤ (2^(t%g))^2 := Nat.pow_le_pow_left hle _
      _ = 2^g := by rw [sq,← pow_add,hr]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd hl hgl)
  refine ⟨hnt,hh,?_⟩
  have hu : (K-1)^2+2*K = K^2+1 := by
    have h : K-1+1=K := by omega
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
  rw [mul_add,← sq,mul_comm K 2]
  omega


/-- If the lower bound fails even after the first comparison of
increments, then the exact multiplier is a small divisor of X+1. -/
theorem forced {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : a p=2^t)
    (hu : a (3*p^2)=a (3*p^2-1)+1) (hv : IsPrimePow (a (3*p^2)))
    (hsmall : a (3*p^2) < 8*(a p)^3) :
    let b := (3*p^2-1)/2
    let δ := a (p^2)-a (p^2-1)
    let τ := a b-a (b-1)
    δ^3 < 16*τ ∨
    ∃ K ℓ : ℕ, 1 < K ∧ K ∣ a p+1 ∧ K ≤ τ+2 ∧ 0 < ℓ ∧ ¬ ℓ ∣ t ∧
      2^ℓ=K*τ+1 ∧ (K-1)^2 ≤ 2^ℓ ∧ a (3*p^2)=2^ℓ*(a p)^2 ∧
      a (3*p^2-1)=K*a b ∧ a (3*p^2-3)=K*a (b-1) := by
  let b := (3*p^2-1)/2
  let δ := a (p^2)-a (p^2-1)
  let τ := a b-a (b-1)
  rcases square_alternative hp hp5 hu hv hsmall with h|⟨K,L,hk,hkl,hL,hK,hH,hG,he,_⟩
  · exact Or.inl h
  right
  obtain ⟨_,r,hr,_,hd,ha⟩ := square_period hp hp5 ht hv hsmall.le
  have hδ : δ=2^r := hd
  have ha' : a (p^2)=δ*(a p)^2 := by rwa [hδ]
  have hm : 3 ≤ p^2 := by nlinarith
  have hδ' : a (p^2)-δ=a (p^2-1) :=
    Nat.sub_sub_self (A211384Prefix.increasing (show p^2-1 < p^2 by omega)).le
  have hT : a (3*p^2)=L*δ*(a p)^2 := by rw [hL,ha',mul_assoc]
  obtain ⟨v,hv'⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hv
  have hpow : L*δ ∣ 2^v := by rw [hv',hT]; exact dvd_mul_right ..
  obtain ⟨ℓ,_,hℓ⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpow
  have hl : 0 < ℓ := by
    have hd : 0 < δ := by rw [hδ]; positivity
    have := Nat.le_mul_of_pos_right L hd
    by_contra! h
    rw [show ℓ=0 by omega,pow_zero] at hℓ
    omega
  have ht' : 0 < t := by
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have he' : 2^ℓ = K*τ+1 := hℓ.symm.trans he
  have hkb : K*a (b-1)=2^ℓ*((a p)^2-1) := by
    rw [show K*a (b-1)=a (3*p^2-3) from hH.symm,hG,← hℓ,← hδ',ha',mul_assoc,
      Nat.mul_sub δ,mul_one]
  have hd' : a p-1 ∣ a (b-1) := by
    rw [OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    apply term_dvd
    have hodd : 2 ∣ p+1 := by obtain ⟨d,hd⟩ := hp.odd_of_ne_two (by omega); omega
    obtain ⟨d,hd⟩ := hodd
    have h : 2*(b-1)=(p-1)*(2*(3*d)) := by
      rw [show 2*(3*d)=3*(p+1) by omega,Nat.sub_mul,one_mul]
      have h' : 2*(b-1)=3*p^2-3 := by
        obtain ⟨x,hx⟩ := (show Odd (p^2) from (hp.odd_of_ne_two (by omega)).pow)
        unfold b
        omega
      rw [h']
      have h''' : 3*p^2 + 3*p = p*(3*(p+1)) := by ring
      omega
    exact ⟨3*d, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (h.trans (by ring))⟩
  have hx : 1 < a p := lt_of_lt_of_le (by omega : 1 < p) (A211384Prefix.increasing.id_le p)
  have hxd := cancel hx he' hkb hd'
  have ⟨hn,hs,hτ⟩ := half hk hl ht' he' (show K ∣ 2^t+1 by rwa [← ht])
  exact ⟨K,ℓ,hk,hxd,hτ,hl,hn,he',hs,by rw [← hℓ,hT],hK,hH⟩

end A211384SquarePlateau
