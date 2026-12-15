import A211384ScaleRapid
import A211384ScaleTwoFactors

/-!
# A lost divisibility forces an earlier surplus of one full greedy modulus
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {i x z d g P : ℕ}

theorem all_mod_dvd (d : ℕ) : M d ∣ a d := by
  apply Finset.lcm_dvd
  intro e he
  exact term_dvd (Nat.mem_properDivisors.mp he).1

theorem all_mod_pos (hd : 0<d) : 0<M d :=
  Nat.pos_of_dvd_of_pos (all_mod_dvd d) (pos _ hd)

structure Surplus (d i z g P : ℕ) : Prop where
  base : 2≤d
  proper : d < i
  divides : d∣i
  lifted : M d∣mult d z*P
  missed : ¬a d∣mult d z*P
  surplus : a d+M d≤mult d z*P
  prime : ∃ q, q.Prime ∧ q∣a d/M d ∧ q∣a z/g

theorem surplus_prime (hd : 0<d) (hg : g∣a z) (hP : g∣P)
    (hl : M d∣mult d z*P) (hm : ¬a d∣mult d z*P) :
    ∃ q, q.Prime ∧ q∣a d/M d ∧ q∣a z/g := by
  have h₀ : a d∣mult d z*P*(a z/g) := by
    obtain ⟨b,hb⟩ := hP
    rw [hb,show mult d z*(g*b)*(a z/g) = mult d z*(g*(a z/g))*b by ring,
      Nat.mul_div_cancel' hg,←mult_eq]
    exact dvd_mul_of_dvd_left (term_dvd (dvd_mul_right ..)) _
  have h₁ := all_mod_pos hd
  have h₂ : a d/M d ∣ mult d z*P/M d*(a z/g) := by
    apply Nat.dvd_of_mul_dvd_mul_left h₁
    rw [←mul_assoc,Nat.mul_div_cancel' hl,Nat.mul_div_cancel' (all_mod_dvd d)]
    exact h₀
  have h₃ : (a d/M d).gcd (a z/g) ≠ 1 := by
    intro hc
    have h₄ := (Nat.coprime_iff_gcd_eq_one.mpr hc).dvd_of_dvd_mul_right h₂
    have h₅ := Nat.mul_dvd_mul_left (M d) h₄
    rw [Nat.mul_div_cancel' hl,Nat.mul_div_cancel' (all_mod_dvd d)] at h₅
    exact hm h₅
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd h₃
  exact ⟨q,hq,hq'.trans (Nat.gcd_dvd_left ..), hq'.trans (Nat.gcd_dvd_right ..)⟩

theorem first_surplus (hi : 3 ≤ i) (hz : 0<z) (hg : g∣a z) (hP : g∣P) (hp : 1<P)
    (he : ∀ d, 2≤d → d ≤ i → a (d-1)<mult d z*P)
    (hu : mult i z*P<a i) :
    ∃ d, Surplus d i z g P := by
  have h₀ : ¬ M i ∣ mult i z*P := by
    intro h
    have h' := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) (Nat.dvd_sub (modulus_dvd hi) h)
    have := greedy i hi
    have := he i (by omega) le_rfl
    omega
  have h₁ : ∃ d, d∣i ∧ d < i ∧ ¬a d∣mult d z*P := by
    by_contra! hall
    apply h₀
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hd
    exact (hall d hd hl).trans (Nat.mul_dvd_mul_right (multiplier_dvd hz hd) _)
  let d := Nat.find h₁
  obtain ⟨hd,hl,hm⟩ := Nat.find_spec h₁
  change d∣i at hd
  change d < i at hl
  change ¬a d∣mult d z*P at hm
  have hd' := Nat.pos_of_dvd_of_pos hd (by omega : 0 < i)
  have hd₂ : 2≤d := by
    by_contra! h
    rw [show d=1 by omega,show a 1=1 by decide] at hm
    exact hm (one_dvd _)
  have hm' : M d∣mult d z*P := by
    apply Finset.lcm_dvd
    intro e he
    obtain ⟨hed,hl'⟩ := Nat.mem_properDivisors.mp he
    have h₃ : a e∣mult e z*P :=
      of_not_not fun hh => Nat.find_min h₁ hl' ⟨hed.trans hd,hl'.trans hl,hh⟩
    exact h₃.trans (Nat.mul_dvd_mul_right (multiplier_dvd hz hed) _)
  refine ⟨d,hd₂,hl,hd,hm',hm,?_,surplus_prime hd' hg hP hm' hm⟩
  have h₂ : a d<mult d z*P := by
    rcases hd₂.eq_or_lt with heq|hd₃
    · have h₄ := Nat.mul_le_mul (mult_lower hz 2) hp
      rw [←heq,show a 2=3 by decide]
      omega
    have h₃ := greedy d hd₃
    have h₄ := he d hd₂ hl.le
    by_contra! h
    rcases h.eq_or_lt with h|h
    · exact hm (dvd_of_eq h.symm)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub (all_mod_dvd d) hm')
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub hm' (all_mod_dvd d))
  omega

theorem Surplus.amplified (h : Surplus d i z g P) (hz : 0<z) (hu : mult i z*P<a i) :
    mult (i/d) (d*z)*(a d+M d) < mult (i/d) d*a d := by
  have h₀ : mult (i/d) (d*z)*mult d z = mult i z := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hz)
    rw [mul_assoc,←mult_eq,←mult_eq,←mult_eq,←mul_assoc,Nat.div_mul_cancel h.divides]
  apply (Nat.mul_le_mul_left _ h.surplus).trans_lt
  rw [←mul_assoc,h₀,←mult_eq (i/d) d,Nat.div_mul_cancel h.divides]
  exact hu

end A211384Global
#print axioms A211384Global.first_surplus
#print axioms A211384Global.Surplus.amplified
