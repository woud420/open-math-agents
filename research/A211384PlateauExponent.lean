import A211384SquarePlateau

/-!
# Exponent restrictions for the exact square plateau

Write X = 4^j, P = 2^ℓ X². Because K divides X+1 and 2^ℓ−1,
the exponent ℓ must be divisible by four. In the range P < 8X³
there are only two cases. Either ℓ ≤ 2j−2 and K divides 2^(2j−ℓ)+1,
or P = 4X³ and K = 5.
-/

namespace A211384PlateauExponent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
open A211384SquarePlateau
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem four {K t ℓ : ℕ} (hk : 1 < K) (ht : 2 ∣ t) (ht' : 0 < t)
    (hx : K ∣ 2^t+1) (hl : K ∣ 2^ℓ-1) :
    4 ∣ ℓ := by
  have hy : K ∣ 2^(2*t)-1 := by
    rw [mul_comm 2 t,pow_mul,show (2^t)^2-1=(2^t+1)*(2^t-1) by
      rw [Nat.mul_sub,mul_one,add_mul,one_mul,← sq]; omega]
    exact dvd_mul_of_dvd_left hx _
  let g := Nat.gcd ℓ (2*t)
  have hgt : g ∣ 2*t := Nat.gcd_dvd_right ..
  have hkg : K ∣ 2^g-1 := by
    unfold g
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hl hy
  have hgb : ¬g ∣ t := by
    intro h
    have hmod : 2^g ≡ 1 [MOD K] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _
      (by decide : 0<2))).mpr hkg).symm
    obtain ⟨n,hn⟩ := h
    have hpow := hmod.pow n
    rw [← pow_mul,← hn,one_pow] at hpow
    have h₁ : 0 < (2:ℕ)^t := by positivity
    have h₂ : K ∣ 2 := (show 2=(2^t+1)-(2^t-1) by omega) ▸ Nat.dvd_sub hx hpow.symm.dvd'
    have := (Nat.dvd_prime Nat.prime_two).mp h₂
    have : K=2 := by omega
    rw [this] at hx
    have h₃ := dvd_pow_self 2 ht'.ne'
    omega
  obtain ⟨r,hr⟩ := hgt
  have ho : ¬2 ∣ r := by
    rintro ⟨s,hs⟩
    apply hgb
    exact ⟨s, Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (by rw [hr,hs]; ring)⟩
  have hc : Nat.Coprime 4 r := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 2
  have hg : 4 ∣ g := hc.dvd_of_dvd_mul_right (by rw [← hr]; omega)
  exact hg.trans (Nat.gcd_dvd_left ..)

private theorem alternatives {K t ℓ : ℕ} (hk : 1 < K) (ht : 2 ∣ t) (ht' : 0 < t)
    (hx : K ∣ 2^t+1) (hl : K ∣ 2^ℓ-1) (hs : ℓ < 3+t) :
    4 ∣ ℓ ∧ ((ℓ+2 ≤ t ∧ K ∣ 2^(t-ℓ)+1) ∨ (ℓ=t+2 ∧ K=5)) := by
  have h₄ := four hk ht ht' hx hl
  refine ⟨h₄,?_⟩
  have h₁ : 2^ℓ ≡ 1 [MOD K] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _
    (by decide : 0<2))).mpr hl).symm
  by_cases h : ℓ ≤ t
  · have hmod := (h₁.mul_right (2^(t-ℓ))).add_right 1
    rw [← pow_add,Nat.add_sub_of_le h,one_mul] at hmod
    have hd := (hmod.dvd_iff dvd_rfl).mp hx
    have hne : ℓ ≠ t := by
      intro he
      rw [he,Nat.sub_self,pow_zero,show 1+1=2 by decide] at hd
      have := (Nat.dvd_prime Nat.prime_two).mp hd
      have : K=2 := by omega
      rw [this] at hx
      have := dvd_pow_self 2 ht'.ne'
      omega
    exact Or.inl ⟨by omega,hd⟩
  right
  have he : ℓ=t+2 := by omega
  have hf : K ∣ 5 := by
    rw [he,pow_add,show (2:ℕ)^2=4 by decide] at hl
    have hd := dvd_mul_of_dvd_left hx 4
    rw [add_mul,one_mul] at hd
    have := Nat.dvd_sub hd hl
    have hh : 0 < (2:ℕ)^t := by positivity
    rwa [show 2^t*4+4-(2^t*4-1)=5 by omega] at this
  exact ⟨he, ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hf).resolve_left hk.ne'⟩


/-- In the short-increment branch, the only value strictly between
a(p)³/4 and the cubic threshold is 4a(p)³. In that case 5τ+1=4a(p). -/
theorem dichotomy {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hu : a (3*p^2)=a (3*p^2-1)+1) (hv : IsPrimePow (a (3*p^2)))
    (hsmall : a (3*p^2) < 8*(a p)^3) :
    let b := (3*p^2-1)/2
    let δ := a (p^2)-a (p^2-1)
    let τ := a b-a (b-1)
    δ^3 < 16*τ ∨
    ∃ K ℓ : ℕ, 1 < K ∧ K ∣ a p+1 ∧ 4 ∣ ℓ ∧ 2^ℓ=K*τ+1 ∧
      a (3*p^2)=2^ℓ*(a p)^2 ∧ a (3*p^2-1)=K*a b ∧
      ((4*a (3*p^2) ≤ (a p)^3 ∧ K ∣ 2^(2*j-ℓ)+1) ∨
       (a (3*p^2)=4*(a p)^3 ∧ K=5 ∧ 5*τ+1=4*a p)) := by
  have ht : a p=2^(2*j) := by rw [pow_mul,hj]; rfl
  have ht' : 0 < 2*j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hj
    have : p ≤ a p := A211384Prefix.increasing.id_le _
    omega
  rcases forced hp hp5 ht hu hv hsmall with h|⟨K,ℓ,hk,hxk,_,_,_,he,_,hP,hK,_⟩
  · exact Or.inl h
  right
  have hd : K ∣ 2^ℓ-1 := by rw [he,Nat.add_sub_cancel]; exact dvd_mul_right ..
  have hℓ : ℓ < 3+2*j := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    apply Nat.lt_of_mul_lt_mul_right (a:=(a p)^2)
    rw [← hP,pow_add,← ht,show (2:ℕ)^3=8 by decide]
    convert hsmall using 1
    ring
  obtain ⟨hf,ha⟩ := alternatives hk (dvd_mul_right 2 j) ht'
    (show K ∣ 2^(2*j)+1 by rwa [← ht]) hd hℓ
  refine ⟨K,ℓ,hk,hxk,hf,he,hP,hK,?_⟩
  rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    refine ⟨?_,h₂⟩
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h₁
    rw [pow_add,← ht,show (2:ℕ)^2=4 by decide] at hh
    rw [hP]
    convert Nat.mul_le_mul_right ((a p)^2) hh using 1 <;> ring
  right
  have hh : 2^ℓ=4*a p := by rw [h₁,pow_add,← ht,mul_comm]; rfl
  refine ⟨by rw [hP,hh]; ring,h₂,?_⟩
  rw [← h₂,← he,hh]

end A211384PlateauExponent
