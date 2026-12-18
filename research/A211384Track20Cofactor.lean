import A211384Track20DivisorTest
import A211384GreedyResidueShape

/-!
# Descent from a small residual factor after removing powers of the prime term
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
variable {j e L c : ℕ}

theorem small_residual (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad n) (hd : p^2∣n) (he : p^2-1∣n-1)
    (hc : a (p^2)=c*(a p)^m) (hs : c≤a p) :
    (c=1 ∨ c=a p) ∧ a (p^2)=a (p^2-1)+1 := by
  let g := a (p^2)-a (p^2-1)
  let Y := a (p-1)
  have h₀ : a p=Y+1 := OMA.A211384.prime_increment _ hp₀ hp
  obtain ⟨l,_,hg,hg',_,_,_,hb⟩ := gap_shape hp hp₀ hu hd he
  change 0<g at hg
  change g<Y at hg'
  have hb₀ : Y∣a (p^2-1) := ⟨_,hb⟩
  have h₁ : 1 ≡ a p [MOD Y] := (Nat.modEq_iff_dvd' (by omega)).mpr
    (by rw [h₀,Nat.add_sub_cancel])
  have h₂ : c ≡ a (p^2) [MOD Y] := by
    simpa only [hc,one_pow,mul_one] using (h₁.pow m).mul_left c
  have h₃ : a (p^2)=a (p^2-1)+g := by unfold g at *;omega
  have h₄ : c ≡ g [MOD Y] := h₂.trans (by
    rw [h₃]
    simpa only [zero_add] using hb₀.modEq_zero_nat.add_right g)
  have h₅ : (a (p^2)).Coprime (a (p^2-1)) := by
    have h : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
    exact (h.of_dvd_left (term_dvd hd)).of_dvd_right (term_dvd he)
  rcases lt_or_ge c Y with h|h
  · have h₆ := h₄.eq_of_lt_of_lt h hg'
    have h₇ : g∣a (p^2) := by rw [←h₆,hc];exact dvd_mul_right ..
    have h₈ : g∣a (p^2-1) := (Nat.dvd_add_left dvd_rfl).mp (h₃ ▸ h₇)
    have := (h₅.of_dvd_left h₇).eq_one_of_dvd h₈
    exact ⟨.inl (by omega),by omega⟩
  have h₆ := (Nat.modEq_iff_dvd' (by omega : g≤c)).mp h₄.symm
  have := Nat.le_of_dvd (by omega : 0<c-g) h₆
  exact ⟨.inr (by omega),by omega⟩

theorem residual_descent (hp : p.Prime) (hp₀ : 6≤p)
    (hu : Bad n) (hd : p^2∣n) (he : p^2-1∣n-1) (ht : p^2<n)
    (hc : a (p^2)=c*(a p)^m) (hs : c≤a p) :
    Bad (p^2) ∧ Earlier n := by
  have h := (small_residual hp (by omega) hu hd he hc hs).2
  have h₀ : 26≤p^2 := by nlinarith
  have h₁ : Bad (p^2) := ⟨by omega,Nat.Prime.not_prime_pow (by decide),by omega,by omega,h⟩
  exact ⟨h₁,p^2,ht,h₁⟩

end A211384Track20
#print axioms A211384Track20.small_residual
#print axioms A211384Track20.residual_descent
