import A211384SquarePlateau

/-!
# Arithmetic of the multiplier and the intermediate term

In the square plateau case the odd multiplier K divides 4^j+1.
Therefore every prime dividing K, and also K itself, is 1 modulo 4.
It follows that B = a((3p²−1)/2) and its increment τ are both 3 modulo
12. Also a(p+1) divides B−τ, so the odd part of a(p+1) can only use
the factors left over after dividing a(p)²−1 by K.
-/

namespace A211384PlateauResidues
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
open A211384SquarePlateau
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem residue {K j : ℕ} (hk : K ∣ 4^j+1) (hj : 0 < j) :
    K%4=1 ∧ ∀ q ∈ K.primeFactors, q%4=1 := by
  have hsq : IsSquare (-1 : ZMod K) := by
    have hm := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    push_cast at hm
    refine ⟨2^j,?_⟩
    rw [← sq,← pow_mul,mul_comm j,pow_mul]
    norm_num
    exact (eq_neg_of_add_eq_zero_left hm).symm
  have ho : ¬2 ∣ K := by
    intro h
    have := h.trans hk
    have := (show 2 ∣ 4 by decide).trans (dvd_pow_self 4 hj.ne')
    omega
  constructor
  · obtain ⟨x,y,h⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq
    have h₁ (z : ℕ) : z^2%4 = 0 ∨ z^2%4 = 1 := by
      rw [Nat.pow_mod]
      have : z%4 ≤ 3 := by omega
      interval_cases h : z%4 <;> decide
    have := h₁ x
    have := h₁ y
    omega
  · intro q hq
    have := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq hsq
    have h : ¬ 2 ∣ q := fun h => ho (h.trans (Nat.dvd_of_mem_primeFactors hq))
    omega

private theorem gap {X B K τ ℓ j : ℕ} (hj : 0 < j) (hx : X = 4^j)
    (hk : K ∣ X+1) (hp : 2^ℓ*X^2=K*B+1)
    (ht : 2^ℓ=K*τ+1) (he : 3 ≤ ℓ) (he' : 2 ∣ ℓ) :
    K%4=1 ∧ (∀ q ∈ K.primeFactors, q%4=1) ∧ B%12=3 ∧ τ%12=3 := by
  rw [hx] at hk hp
  have ⟨hr,hf⟩ := residue hk hj
  have h₃ : 4^j%3=1 := by
    have h : 4^j ≡ 1^j [MOD 3] := (show 4 ≡ 1 [MOD 3] by decide).pow _
    rw [one_pow] at h
    exact h
  have h₄ : 4 ∣ 2^ℓ := (show 4 ∣ (2:ℕ)^2 by decide).trans (pow_dvd_pow _ (by omega))
  have h₂ : 2^ℓ%3=1 := by
    obtain ⟨n,rfl⟩ := he'
    rw [pow_mul,show (2:ℕ)^2=4 by decide]
    have h : 4^n ≡ 1^n [MOD 3] := (show 4 ≡ 1 [MOD 3] by decide).pow _
    rw [one_pow] at h
    exact h
  have h₅ : 3 ∣ K*τ := by omega
  have h₆ : 3 ∣ K*B := by
    have h : 2^ℓ*(4^j)^2%3=1 := by rw [Nat.mul_mod,h₂,Nat.pow_mod,h₃]
    omega
  have h₇ : ¬ 3 ∣ K := by intro h; have := h.trans hk; omega
  have hβ := (Nat.prime_three.dvd_mul.mp h₆).resolve_left h₇
  have hτ := (Nat.prime_three.dvd_mul.mp h₅).resolve_left h₇
  have h₈ := dvd_mul_of_dvd_left h₄ ((4^j)^2)
  have h₉ : K*B%4=B%4 := by rw [Nat.mul_mod,hr,one_mul,Nat.mod_mod]
  have h₁₀ : K*τ%4=τ%4 := by rw [Nat.mul_mod,hr,one_mul,Nat.mod_mod]
  exact ⟨hr,hf,by omega,by omega⟩


private theorem leaves {X E B K τ ℓ : ℕ} (hX : 1 < X) (hk : K ∣ X+1)
    (hp : 2^ℓ*X^2=K*B+1) (ht : 2^ℓ=K*τ+1)
    (hK : K%4=1) (hd : E ∣ B-τ) :
    K*E ∣ 2^ℓ*(X^2-1) ∧
    ∀ d : ℕ, Odd d → d ∣ E → K*d ∣ X^2-1 ∧ K*Nat.gcd d (X+1) ∣ X+1 := by
  have h₁ : K*(B-τ)=2^ℓ*(X^2-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one]
    omega
  have h₂ : K*E ∣ 2^ℓ*(X^2-1) := h₁ ▸ Nat.mul_dvd_mul_left _ hd
  refine ⟨h₂,?_⟩
  intro d ho hd'
  have hc' : Nat.Coprime (K*d) 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨r,hr⟩ := ho
    rcases Nat.prime_two.dvd_mul.mp h with hh|hh <;> omega
  have hc := hc'.pow_right ℓ
  have h₃ : K*d ∣ X^2-1 := hc.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_left K hd').trans h₂)
  refine ⟨h₃,?_⟩
  have hf : X^2-1=(X-1)*(X+1) := by rw [Nat.sub_mul,one_mul,mul_add,mul_one,← sq]; omega
  rw [hf] at h₃
  have h₄ : K*Nat.gcd d (X+1) ∣ (X-1)*(X+1) :=
    (Nat.mul_dvd_mul_left K (Nat.gcd_dvd_left d (X+1))).trans h₃
  have h₅ : Nat.Coprime (K*Nat.gcd d (X+1)) (X-1) := by
    apply Nat.coprime_of_dvd'
    intro p hp hp₁ hp₂
    have hx : p ∣ X+1 := by
      rcases hp.dvd_mul.mp hp₁ with h|h
      · exact h.trans hk
      · exact h.trans (Nat.gcd_dvd_right ..)
    have ht' : p ∣ 2 := (show 2=(X+1)-(X-1) by omega) ▸ Nat.dvd_sub hx hp₂
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht'
    have hd'' := hp₁.trans (Nat.mul_dvd_mul_left K (Nat.gcd_dvd_left ..))
    exact False.elim ((Nat.prime_two.coprime_iff_not_dvd.mp hc'.symm) (he ▸ hd''))
  exact h₅.dvd_of_dvd_mul_left h₄


/-- A simultaneous condition on the odd part of a(p+1), the
intermediate term and the multiplier in the square plateau case. -/
theorem arithmetic {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : a p=4^j)
    (hu : a (3*p^2)=a (3*p^2-1)+1) (hv : IsPrimePow (a (3*p^2)))
    (hsmall : a (3*p^2) < 8*(a p)^3) :
    let b := (3*p^2-1)/2
    let δ := a (p^2)-a (p^2-1)
    let τ := a b-a (b-1)
    δ^3 < 16*τ ∨
    ∃ K ℓ : ℕ, 1 < K ∧ K ∣ a p+1 ∧ K ≤ τ+2 ∧ 2^ℓ=K*τ+1 ∧
      a (3*p^2)=2^ℓ*(a p)^2 ∧ a (3*p^2-1)=K*a b ∧
      K%4=1 ∧ (∀ q ∈ K.primeFactors, q%4=1) ∧ a b%12=3 ∧ τ%12=3 ∧
      K*a (p+1) ∣ 2^ℓ*((a p)^2-1) ∧
      ∀ d : ℕ, Odd d → d ∣ a (p+1) →
        K*d ∣ (a p)^2-1 ∧ K*Nat.gcd d (a p+1) ∣ a p+1 := by
  let b := (3*p^2-1)/2
  let τ := a b-a (b-1)
  have ht : a p=2^(2*j) := by rw [pow_mul,hj]; rfl
  have hx : 1 < a p := lt_of_lt_of_le (by omega : 1 < p) (A211384Prefix.increasing.id_le p)
  have hj' : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hj
    omega
  rcases forced hp hp5 ht hu hv hsmall with h|⟨K,ℓ,hk,hxk,hkτ,hl,_,he,_,hP,hK,_⟩
  · exact Or.inl h
  right
  have hodd : Odd (3*p^2) := (by decide : Odd 3).mul (hp.odd_of_ne_two (by omega)).pow
  have hm : 3 ≤ p^2 := by nlinarith
  have hv' : 2^(ℓ+2*j*2) = a (3*p^2) := by rw [pow_add,pow_mul,← ht,hP]
  have h₂ := power_two_exponent_even (by omega) (by obtain ⟨r,hr⟩ := hodd; omega) hu hv'
  have hℓ : 2 ∣ ℓ := by omega
  have he' : 2^ℓ=K*τ+1 := he
  have hp' : 2^ℓ*(a p)^2=K*a b+1 := hP.symm.trans (hu.trans (congrArg (·+1) hK))
  have he₃ : 3 ≤ ℓ := by
    by_contra! hh
    have h₂' := Nat.pow_le_pow_right (by decide : 0<2)
      (show ℓ ≤ 2 by omega)
    have h₀ := Nat.sub_pos_of_lt (A211384Prefix.increasing (show b-1 < b by unfold b; omega))
    have hu' : K ≤ K*τ := Nat.le_mul_of_pos_right _ h₀
    have hx₃ : (a p+1)%3=2 := by
      have h : 4^j ≡ 1^j [MOD 3] := (show 4 ≡ 1 [MOD 3] by decide).pow _
      rw [one_pow] at h
      have h₁ : 4^j%3=1 := h
      omega
    have hx₂ : ¬2 ∣ a p+1 := by
      have := (by decide : 2 ∣ 4).trans (dvd_pow_self 4 hj'.ne')
      omega
    have hK' : K=2 ∨ K=3 := by omega
    rcases hK' with rfl|rfl <;> omega
  obtain ⟨hr,hf,hb,hτ⟩ := gap hj' hj hxk hp' he' he₃ hℓ
  have hd : a (p+1) ∣ a b-τ := by
    rw [show a b-τ=a (b-1) from Nat.sub_sub_self
      (A211384Prefix.increasing (show b-1 < b by unfold b; omega)).le]
    apply term_dvd
    obtain ⟨d,hd⟩ := hp.odd_of_ne_two (by omega)
    have he : 2*(b-1)=(p+1)*(2*(3*d)) := by
      have h' : 2*(b-1)=3*p^2-3 := by
        obtain ⟨x,hx⟩ := hodd
        unfold b
        omega
      rw [h',hd]
      have h'' : 3*(2*d+1)^2=(2*d+1+1)*(2*(3*d))+3 := by ring
      omega
    exact ⟨3*d,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (he.trans (by ring))⟩
  exact ⟨K,ℓ,hk,hxk,hkτ,he,hP,hK,hr,hf,hb,hτ,leaves hx hxk hp' he' hr hd⟩

end A211384PlateauResidues
