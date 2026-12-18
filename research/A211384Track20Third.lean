import A211384EdgeSemiGcd
import A211384Track20Step
import A211384Aligned22Smooth

/-!
# Residues at every prime factor of an aligned lower cofactor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V j : ℕ}

theorem proper_lower (h : Aligned n p q l V) (ho : ¬2∣l)
    (hr : r.Prime) (hd : r∣l) :
    ∃ u, V=a r*u ∧ a r%3=1 ∧ u%3=2 ∧ 2≤u := by
  obtain ⟨u,hu⟩ := (term_dvd hd).trans h.quotients.2.2.2.2.2
  have h₀ := h.odd_residue ho
  have h₁ := odd_prime_mod hr (fun hh => ho (hh.trans hd))
  rw [hu,Nat.mul_mod,h₁,one_mul,Nat.mod_mod] at h₀
  exact ⟨u,hu,h₁,h₀,by omega⟩

theorem composite_lower (h : Aligned n p q l V) : ¬V.Prime := by
  intro hv
  obtain ⟨hp,hl,_⟩ := h.limits
  by_cases ho : 2∣l
  · have h₀ := (show 3∣a 2 by decide).trans ((term_dvd ho).trans h.quotients.2.2.2.2.2)
    have h₁ := ((Nat.dvd_prime hv).mp h₀).resolve_left (by decide)
    have h₂ := mult_lower h.left.pos (l+1)
    rw [h.quotients.1] at h₂
    have h₃ := A211384Reflect19.Aligned.small_growth (by omega : 3≤l+1) (by omega)
      (by omega : 600≤p)
    rw [mult_eq (l+1) p,h.quotients.1] at h₃
    have := Nat.lt_of_mul_lt_mul_right h₃
    have := increasing.monotone (by omega : 3≤l+1)
    have : a 3=4 := by decide
    omega
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : l≠1)
  obtain ⟨u,hu,_,_,h₀⟩ := proper_lower h ho hr hd
  have h₁ := hr.two_le.trans (increasing.id_le r)
  have h₂ := Nat.mul_le_mul_left (a r) h₀
  rw [mul_two,←hu] at h₂
  exact ((Nat.dvd_prime hv).mp (show a r∣V from ⟨u,hu⟩)).elim (by omega) (by omega)

theorem mod_power (hV : V%3=2) (he : V=r^j) : r%3=2 ∧ j%2=1 := by
  have h₀ : j≠0 := by intro hz;rw [he,hz,pow_zero] at hV;omega
  have h₁ : r%3=2 := by
    rw [he,Nat.pow_mod] at hV
    by_contra! hh
    rcases (show r%3=0 ∨ r%3=1 by omega) with h|h
    · rw [h,zero_pow h₀] at hV;omega
    rw [h,one_pow] at hV;omega
  refine ⟨h₁,?_⟩
  by_contra! hh
  obtain ⟨u,hu⟩ := (show 2∣j by omega)
  rw [he,hu,pow_mul,Nat.pow_mod,show r^2%3=1 by rw [Nat.pow_mod,h₁],one_pow] at hV
  omega

end A211384Track20
#print axioms A211384Track20.proper_lower
#print axioms A211384Track20.composite_lower
#print axioms A211384Track20.mod_power
