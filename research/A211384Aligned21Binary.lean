import A211384Aligned21Round

/-!
# Parity and square restrictions from an intervening prime
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem binary_round (h : Aligned n p q l V) (hk : 2∣l+1)
    (hp : (2*p-1).Prime) :
    let A := mult 2 (p-1)
    let B := mult 2 p
    A≤B ∧ B≤A+2 ∧ 3∣B ∧ A∣V+1 ∧ B∣V+1 := by
  intro A B
  obtain ⟨r,hr⟩ := hk
  have hr' : r*2=l+1 := (mul_comm ..).trans hr.symm
  have hp' := h.odd
  have ha : 2≤A := mult_lower (by omega : 0<p-1) _
  have h₀ := (h.reverse_factor hr').2.1
  have h₁ := OMA.A211384.prime_increment _ (by omega : 3≤2*p-1) hp
  rw [show 2*p-1-1=2*(p-1) by omega,mult_eq 2 (p-1)] at h₁
  change a (2*p-1)=A*a (p-1)+1 at h₁
  have h₂ := h.left.eq_two_or_odd.resolve_left (by omega)
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd (by omega : 2∣p-1))
  have h₄ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 p))
  rw [mult_eq] at h₄
  have h₅ := OMA.A211384.prime_increment p hp' h.left
  have h₆ : 3∣B := (Nat.prime_three.dvd_mul.mp h₄).resolve_right (by omega)
  have prod (x : ℕ) (hx : 0<x) : mult 2 x ∣ mult (l+1) x := by
    refine ⟨mult r (2*x),?_⟩
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
    rw [mul_comm (mult 2 x),←mult_eq,mul_assoc,←mult_eq,←mult_eq,←hr',mul_assoc]
  have h₇ : ∃ z, A≤z ∧ z≤A+2 ∧ 3∣z := by
    refine ⟨A+(3-A%3)%3,by omega,by omega,by omega⟩
  obtain ⟨z,hz,hz',hd⟩ := h₇
  refine ⟨h₀,?_,h₆,by rw [←h.quotients.2.2.1];exact prod _ (by omega),
    by rw [←h.quotients.1];exact prod _ h.left.pos⟩
  refine le_trans (h.prime_least Nat.prime_two
    (dvd_mul_of_dvd_left (show a 2∣z by rw [show a 2=3 by decide];exact hd) _) ?_) hz'
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hz)
  rw [h₅,mul_add,mul_one];omega

theorem binary_obstruction (h : Aligned n p q l V) (hk : 2∣l+1)
    (hp : (2*p-1).Prime) (hl : 3∣l) :
    let A := mult 2 (p-1)
    let B := mult 2 p
    (A%6=3 ∧ B=A) ∨
      (A%6=1 ∧ B=A+2 ∧ A*(A+2)∣V+1) := by
  intro A B
  have h₀ := (show 4∣a 3 by decide).trans ((term_dvd hl).trans h.quotients.2.2.2.2.2)
  obtain ⟨ha,hb,hc,hd,hf⟩ := h.binary_round hk hp
  have ho : ¬2∣A := fun hh => by have := hh.trans hd;omega
  have ho' : ¬2∣B := fun hh => by have := hh.trans hf;omega
  change A≤B at ha
  change B≤A+2 at hb
  change 3∣B at hc
  by_cases he : B=A
  · exact .inl ⟨by omega,he⟩
  have he' : B=A+2 := by omega
  have hg : A.Coprime (A+2) := by
    rw [add_comm,Nat.coprime_add_self_right];exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm
  exact .inr ⟨by omega,he',hg.mul_dvd_of_dvd_of_dvd hd (he' ▸ (show B∣V+1 from hf))⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.binary_round
#print axioms A211384Reflect19.Aligned.binary_obstruction
