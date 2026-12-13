import A211384ResidueFifth

/-!
# Factor pairs for a fifth-power divisor

At a unit step with a(p²) ∣ a(p)⁵ and 9 ∤ a(p−1), one has
a(p)=ts and a(p²)=t⁵s with t and s coprime. Their difference is a
multiple of 72 but not of 27. Thus a(p)≡1 modulo 24 and the valuation
of any prime either stays the same or increases by a factor of five.
-/

namespace A211384ResiduePair
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private theorem units (t s : ℕ) (ha : t^5*s ≡ 1 [MOD 216]) :
    Nat.Coprime 72 t ∧ t^6 ≡ 1 [MOD 72] ∧ t^2 ≡ 1 [MOD 24] := by
  have hc : Nat.Coprime 216 (t^5*s) := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,ha.gcd_eq]
    exact Nat.gcd_one_left _
  have hd : t ∣ t^5*s := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 5 ≠ 0)) _
  have h : Nat.Coprime 72 t := (hc.of_dvd_left (by decide : 72 ∣ 216)).of_dvd_right hd
  have ht : (t%72).Coprime 72 := by
    rw [Nat.coprime_iff_gcd_eq_one,(Nat.mod_modEq t 72).gcd_eq]
    exact h.symm.gcd_eq_one
  have table : ∀ i : Fin 72, i.val.Coprime 72 →
      i.val^6 % 72 = 1 ∧ i.val^2 % 24 = 1 := by decide
  obtain ⟨h6,h2⟩ := table ⟨t%72,by omega⟩ ht
  refine ⟨h,?_,?_⟩
  · change t^6 % 72 = 1
    rw [Nat.pow_mod]
    exact h6
  have hm := ((Nat.mod_modEq t 72).of_dvd (by decide : 24 ∣ 72)).pow 2
  exact hm.symm.trans (show (t%72)^2 ≡ 1 [MOD 24] from h2)

theorem residues {t s : ℕ} (ha : t^5*s ≡ 1 [MOD 216]) :
    s ≡ t [MOD 72] ∧ t*s ≡ 1 [MOD 24] ∧
      (s ≡ t [MOD 27] → t*s ≡ 1 [MOD 9]) := by
  obtain ⟨hc,h6,h2⟩ := units t s ha
  have hst : s ≡ t [MOD 72] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right 5).gcd_eq_one
    rw [← pow_succ]
    exact (ha.of_dvd (by decide)).trans h6.symm
  refine ⟨hst,?_,?_⟩
  · rw [sq] at h2
    exact ((hst.of_dvd (by decide : 24 ∣ 72)).mul_left _).trans h2
  intro h27
  have hh : t^6 ≡ 1 [MOD 27] := by
    rw [pow_succ]
    exact (h27.symm.mul_left _).trans (ha.of_dvd (by decide))
  have table : ∀ i : Fin 27, i.val^6 % 27 = 1 → i.val^2 % 9 = 1 := by decide
  change t^6%27 = 1 at hh
  rw [Nat.pow_mod] at hh
  have hh' : (t%27)^2 ≡ 1 [MOD 9] := table ⟨t%27,by omega⟩ hh
  have ht := ((Nat.mod_modEq t 27).of_dvd (by decide : 9 ∣ 27)).pow 2
  have ht' := ht.symm.trans hh'
  rw [sq] at ht'
  exact ((h27.of_dvd (by decide : 9 ∣ 27)).mul_left _).trans ht'

theorem shape {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^5) (h9 : ¬9 ∣ a (p-1)) :
    a p % 24 = 1 ∧ ∃ t s : ℕ, a p = t*s ∧ t.Coprime s ∧ a (p^2) = t^5*s ∧
      s ≡ t [MOD 72] ∧ ¬ s ≡ t [MOD 27] := by
  have hp3 : 3 ≤ p := by omega
  have hx := OMA.A211384.prime_increment p hp3 hp
  rcases A211384ResidueFifth.primitive_fifth hp hp5 hu hd with h|h|⟨t,s,hs,hg,ht⟩
  · omega
  · apply False.elim
    apply h9 (A211384ResidueFourth.nine hp hp5 hu _)
    rw [h]
    exact pow_dvd_pow _ (by decide)
  have he : a (p^2) = t^5*s := by rw [ht,hs]; ring
  obtain ⟨_,_,_,_,hb,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have h216 := (A211384FreeResidue.forced hp hp5 hb).2.1
  have ha : t^5*s ≡ 1 [MOD 216] := by
    rw [← he,hu]
    simpa using h216.modEq_zero_nat.add_right 1
  obtain ⟨h₁,h₂,h₃⟩ := residues ha
  refine ⟨by rw [hs]; exact h₂,t,s,hs,hg,he,h₁,fun h => ?_⟩
  have h₄ := h₃ h
  rw [← hs] at h₄
  change a p % 9 = 1 at h₄
  omega

theorem multiplicity {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^5) (h9 : ¬9 ∣ a (p-1))
    {r : ℕ} (hr : r.Prime) :
    (a (p^2)).factorization r = (a p).factorization r ∨
      (a (p^2)).factorization r = 5*(a p).factorization r := by
  obtain ⟨_,t,s,hx,hg,ha,_⟩ := shape hp hp5 hu hd h9
  have hpos := positive p hp.pos
  rw [hx] at hpos
  have ht := Nat.pos_of_mul_pos_right hpos
  have hs := Nat.pos_of_mul_pos_left hpos
  rw [hx,ha,Nat.factorization_mul ht.ne' hs.ne',
    Nat.factorization_mul (pow_pos ht 5).ne' hs.ne',Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : r ∣ t
  · right
    have h' := hr.coprime_iff_not_dvd.mp (hg.of_dvd_left h)
    rw [Nat.factorization_eq_zero_of_not_dvd h']
    omega
  left
  rw [Nat.factorization_eq_zero_of_not_dvd h]

theorem excess {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (h27 : ¬27 ∣ a (p-1)) (h8 : ¬8 ∣ a (p-1)) :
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
  have hp3 : 3 ≤ p := by omega
  have hx := OMA.A211384.prime_increment p hp3 hp
  rcases A211384ResidueFifth.primitive_fifth hp hp5 hu hd with ht|ht|⟨t,s,hs,_,ht⟩
  · omega
  · have hd' : a (p^2) ∣ (a p)^4 := by rw [ht]; exact pow_dvd_pow _ (by decide)
    rcases A211384ResidueFourth.fourth hp hp5 hu hd' with h'|h' <;> omega
  obtain ⟨_,_,_,_,hb,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have h216 := (A211384FreeResidue.forced hp hp5 hb).2.1
  have ha : t^5*s ≡ 1 [MOD 216] := by
    rw [show t^5*s=a (p^2) by rw [ht,hs]; ring,hu]
    simpa using h216.modEq_zero_nat.add_right 1
  have hr := (residues ha).2.1
  rw [← hs] at hr
  change a p % 24 = 1 at hr
  omega

end A211384ResiduePair
