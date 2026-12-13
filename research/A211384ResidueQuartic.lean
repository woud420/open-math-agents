import A211384ResiduePair

/-!
# A large part of a(p−1) supporting square roots of −1

If a(p²)=t⁵s is a unit step and a(p)=ts with t≠s and t,s>1,
then G=gcd(a(p−1),t²+1) divides t+s and G⁴>a(p).
Every odd prime factor of G is 1 modulo 4. The hypotheses
on t,s are automatic when 9 ∤ a(p−1) and a(p²) divides a(p)⁵.
-/

namespace A211384ResidueQuartic
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private theorem bound {Y t s : ℕ} (ht : 1 < t) (hs : 1 < s)
    (hts : t ≠ s) (hx : Y+1=t*s) (hd : t^4 ≡ 1 [MOD Y]) :
    let G := Nat.gcd Y (t^2+1)
    min t s < G ∧ G ∣ t+s ∧ t*s < G^4 := by
  let G := Nat.gcd Y (t^2+1)
  let D := Nat.gcd Y (t^2-1)
  have hc : t*s ≡ 1 [MOD Y] := by rw [← hx,Nat.modulus_add_modEq_iff]
  have ht1 : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  have hD : t^2 ≡ 1 [MOD D] :=
    ((Nat.modEq_iff_dvd' ht1).mpr (show D ∣ t^2-1 from Nat.gcd_dvd_right ..)).symm
  have hd' : Y ∣ D*G := by
    apply Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr
    rw [mul_comm,← Nat.pow_two_sub_pow_two,one_pow,show (t^2)^2=t^4 by ring]
    exact hd.symm.dvd'
  have hd₁ : t ≡ s [MOD D] := by
    have h₁ : t*s ≡ 1 [MOD D] := hc.of_dvd (Nat.gcd_dvd_left ..)
    have h₂ := h₁.mul_left t
    rw [← mul_assoc,← sq,mul_one] at h₂
    simpa using h₂.symm.trans (hD.mul_right s)
  have hg₁ : G ∣ t+s := by
    have h₁ : t*s ≡ 1 [MOD G] := hc.of_dvd (Nat.gcd_dvd_left ..)
    have h₂ := h₁.mul_left t
    rw [← mul_assoc,← sq,mul_one] at h₂
    have h₃ : G ∣ t^2*s+s := by
      rw [show t^2*s+s=(t^2+1)*s by ring]
      exact (show G ∣ t^2+1 from Nat.gcd_dvd_right ..).mul_right s
    exact ((h₂.add_right s).dvd_iff (dvd_refl G)).mp h₃
  have hy : 0 < Y := by nlinarith
  have h₁ : Y ≤ D*G := Nat.le_of_dvd (by
    have hdpos : 0 < D := Nat.gcd_pos_of_pos_left _ hy
    have hgpos : 0 < G := Nat.gcd_pos_of_pos_left _ hy
    positivity) hd'
  have hmin : min t s < G := by
    by_contra! he
    rcases lt_or_gt_of_ne hts with h|h
    · rw [min_eq_left h.le] at he
      have hD' := Nat.le_of_dvd (show 0 < s-t by omega) hd₁.dvd'
      have h₂ : D*G ≤ (s-t)*t := Nat.mul_le_mul hD' he
      rw [Nat.sub_mul] at h₂
      have h₃ : 1 < t*t := by nlinarith
      rw [mul_comm s t] at h₂
      omega
    rw [min_eq_right h.le] at he
    have hD' := Nat.le_of_dvd (show 0 < t-s by omega) hd₁.symm.dvd'
    have h₂ : D*G ≤ (t-s)*s := Nat.mul_le_mul hD' he
    rw [Nat.sub_mul] at h₂
    have h₃ : 1 < s*s := by nlinarith
    omega
  have hmin4 : (min t s)^4 ≡ 1 [MOD Y] := by
    rcases min_choice t s with h|h
    · rwa [h]
    have hts4 := hc.pow 4
    rw [mul_pow,one_pow] at hts4
    rw [h]
    simpa using (hd.mul_right _).symm.trans hts4
  have hlt4 := one_lt_pow₀ (lt_min ht hs) (by decide : 4 ≠ 0)
  have hl := Nat.le_of_dvd (show 0 < (min t s)^4-1 by omega) hmin4.symm.dvd'
  have h₄ := Nat.pow_lt_pow_left hmin (by decide : 4 ≠ 0)
  exact ⟨hmin,hg₁,show t*s < G^4 by omega⟩

private theorem primes {G t : ℕ} (hg : 2 < G) (hd : G ∣ t^2+1) :
    (∀ q, Nat.Prime q → q ∣ G → q ≠ 2 → q%4=1) ∧
      ∃ q, Nat.Prime q ∧ q ∣ G ∧ q%4=1 := by
  have h : ∀ q, Nat.Prime q → q ∣ G → q ≠ 2 → q%4=1 := by
    intro q hq hqg hne
    have : Fact q.Prime := ⟨hq⟩
    have he : (t:ZMod q)^2 = -(1:ZMod q)^2 := by
      rw [one_pow]
      apply eq_neg_of_add_eq_zero_left
      simpa using (ZMod.natCast_eq_zero_iff ..).mpr (hqg.trans hd)
    have hm := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' one_ne_zero he
    obtain ⟨k,hk⟩ := hq.odd_of_ne_two hne
    omega
  refine ⟨h,?_⟩
  have hn : ¬4 ∣ G := by
    intro hg'
    have ht := hg'.trans hd
    have hh : t^2%4 = 0 ∨ t^2%4 = 1 := by
      rw [Nat.pow_mod]
      have table : ∀ i : Fin 4, i.val^2%4=0 ∨ i.val^2%4=1 := by decide
      exact table ⟨t%4,by omega⟩
    omega
  by_cases he : 2 ∣ G
  · obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : G/2 ≠ 1)
    have hqg := hqd.trans (Nat.div_dvd_of_dvd he)
    have hne : q ≠ 2 := by intro h; subst q; omega
    exact ⟨q,hq,hqg,h q hq hqg hne⟩
  obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd (by omega : G ≠ 1)
  exact ⟨q,hq,hqg,h q hq hqg (by intro h; subst q; contradiction)⟩

theorem quartic {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^5) (h9 : ¬9 ∣ a (p-1)) :
    ∃ t s G : ℕ, a p = t*s ∧ a (p^2) = t^5*s ∧
      2 < t ∧ 2 < s ∧ G ∣ a (p-1) ∧ G ∣ t^2+1 ∧ G ∣ t+s ∧ a p < G^4 ∧
      (∀ q, Nat.Prime q → q ∣ G → q ≠ 2 → q%4=1) ∧
      ∃ q, Nat.Prime q ∧ q ∣ G ∧ q%4=1 := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨h24,t,s,hx,_,ha,_,h27⟩ := A211384ResiduePair.shape hp hp5 hu hd h9
  have hy := OMA.A211384.prime_increment p hp3 hp
  have hxy : a (p-1)+1=t*s := hy.symm.trans hx
  have hpos := positive p hp.pos
  rw [hx] at hpos
  have ht₀ := Nat.pos_of_mul_pos_right hpos
  have hs₀ := Nat.pos_of_mul_pos_left hpos
  have ht : 1 < t := by
    by_contra! he
    have ht1 : t=1 := by omega
    have hi := increasing (show p < p^2 by nlinarith)
    rw [ht1,one_pow,one_mul] at ha
    rw [ht1,one_mul] at hx
    omega
  have hs : 1 < s := by
    by_contra! he
    have hs1 : s=1 := by omega
    rw [hs1,mul_one] at hx ha
    obtain ⟨_,_,_,_,hb,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
    have h216 := (A211384FreeResidue.forced hp hp5 hb).2.1
    have ht5 : t^5%9 = 1 := by omega
    rw [Nat.pow_mod] at ht5
    have table : ∀ i : Fin 9, i.val^5%9=1 → i.val=1 := by decide
    have hm : t%9=1 := table ⟨t%9,by omega⟩ ht5
    omega
  have ht2 : 2 < t := by
    by_contra! h
    rw [show t=2 by omega] at hx
    omega
  have hs2 : 2 < s := by
    by_contra! h
    rw [show s=2 by omega] at hx
    omega
  have hts : t ≠ s := by
    intro h
    apply h27
    rw [h]
  have h4 : t^4 ≡ 1 [MOD a (p-1)] := by
    have he : t*s ≡ 1 [MOD a (p-1)] := by rw [← hxy,Nat.modulus_add_modEq_iff]
    have hb : a (p-1) ∣ a (p^2-1) := term_dvd (by simpa using Nat.sub_dvd_pow_sub_pow p 1 2)
    have h₁ : t^4*(t*s) ≡ 1 [MOD a (p-1)] := by
      rw [← mul_assoc,← pow_succ,← ha,hu]
      simpa using hb.modEq_zero_nat.add_right 1
    simpa using (he.mul_left (t^4)).symm.trans h₁
  obtain ⟨hg,hg₁,hg₂⟩ := bound ht hs hts hxy h4
  let G := Nat.gcd (a (p-1)) (t^2+1)
  have hg' : 2 < G := (lt_min ht2 hs2).trans hg
  exact ⟨t,s,G,hx,ha,ht2,hs2,Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..,hg₁,
    hx.symm ▸ hg₂,primes hg' (Nat.gcd_dvd_right ..)⟩

theorem excess {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (h9 : ¬9 ∣ a (p-1))
    (hq : ∀ q, Nat.Prime q → q ∣ a (p-1) → q%4 ≠ 1) :
    ∃ r : ℕ, r.Prime ∧ 5*(a p).factorization r < (a (p^2)).factorization r := by
  by_contra! h
  have hd : a (p^2) ∣ (a p)^5 := by
    rw [← Nat.factorization_le_iff_dvd (positive _ (pow_pos hp.pos 2)).ne'
      (pow_pos (positive _ hp.pos) 5).ne',Nat.factorization_pow]
    intro r
    rw [Finsupp.smul_apply,smul_eq_mul]
    by_cases hr : r.Prime
    · exact h r hr
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.zero_le _
  obtain ⟨_,_,_,_,_,_,_,hg,_,_,_,_,q,hp',hgd,he⟩ := quartic hp hp5 hu hd h9
  exact hq q hp' (hgd.trans hg) he

end A211384ResidueQuartic
