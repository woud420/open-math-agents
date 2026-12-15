import A211384TriFour
import A211384DropSplit

/-!
# Simultaneous constraints on the proper cofactors of an even drop
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Prong A211384Drop A211384Tri

variable {m b N : ℕ}

/-- Only multipliers on the odd prime deletions need to be covered. -/
def CofactorCover (m b : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, p ≠ 2 → mult 2 (m/p) ∣ b

theorem CofactorCover.modulus (h : CofactorCover m b) (hm : 0 < m) : M (2*m) ∣ b*a m := by
  apply from_cofactors (by omega)
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases he : p = 2
  · rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_left ..
  have h₀ := (hp.dvd_mul.mp hd).resolve_left fun hh =>
    he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  rw [Nat.mul_div_assoc _ h₀,mult_eq]
  exact Nat.mul_dvd_mul (h p (Nat.mem_primeFactors.mpr ⟨hp,h₀,hm.ne'⟩) he)
    (term_dvd (Nat.div_dvd_of_dvd h₀))

theorem CofactorCover.ratio (h : CofactorCover m b) (hm : 4 ≤ m) (hv : mult 2 (2*m)=2)
    (hw : 2 < mult 2 (2*m-1)) :
    (a (2*m)=M (2*m) ∧ mult 2 m ∣ b) ∨
    (a (2*m)=2*M (2*m) ∧ mult 2 (2*m-1)=3 ∧
      M (2*m) ≤ a (2*m-1) ∧ 3*a (2*m-1) < 4*M (2*m) ∧ mult 2 m ∣ 2*b) := by
  have hd := h.modulus (by omega)
  have h₀ := pos m (by omega)
  rcases (sharp_drop (by omega) hv hw).2 with ha|⟨ha,hv',h₁,h₂⟩
  · refine .inl ⟨ha,Nat.dvd_of_mul_dvd_mul_right h₀ ?_⟩
    rwa [←mult_eq,ha]
  refine .inr ⟨ha,hv',h₁,h₂,Nat.dvd_of_mul_dvd_mul_right h₀ ?_⟩
  rw [←mult_eq,ha,mul_assoc]
  exact Nat.mul_dvd_mul_left _ hd

theorem CofactorCover.limit (h : CofactorCover m b) (hm : 4 ≤ m) (hb : 0 < b)
    (hv : mult 2 (2*m)=2) (hw : 2 < mult 2 (2*m-1)) :
    mult 2 m ≤ 2*b ∧ (m ≤ 2^128 → 20 < b) ∧ (b ≤ 40 → m ≤ 2^128 →
      a (2*m)=2*M (2*m) ∧ mult 2 (2*m-1)=3 ∧ mult 2 m=2*b) := by
  have hx : m ≤ 2^128 → 40 < mult 2 m := by
    intro hu
    have ht := drop_growth (by omega) (by norm_num at hu ⊢;omega) hv
    rw [show (2*m+1)/2=m by omega,mult_eq 2 m] at ht
    exact Nat.lt_of_mul_lt_mul_right ht
  rcases h.ratio hm hv hw with ⟨_,hd⟩|⟨ha,hv',_,_,hd⟩
  · have := Nat.le_of_dvd hb hd
    exact ⟨by omega,fun hu => by have := hx hu;omega,fun _ hu => by have := hx hu;omega⟩
  have hle := Nat.le_of_dvd (by omega : 0 < 2*b) hd
  refine ⟨hle,fun hu => by have := hx hu;omega,fun hb' hu => ⟨ha,hv',?_⟩⟩
  have hh := hx hu
  by_contra! he
  have := Nat.le_of_dvd (show 0 < 2*b-mult 2 m by omega) (Nat.dvd_sub hd (dvd_refl _))
  omega

end A211384Edge
#print axioms A211384Edge.CofactorCover.modulus
#print axioms A211384Edge.CofactorCover.ratio
#print axioms A211384Edge.CofactorCover.limit
