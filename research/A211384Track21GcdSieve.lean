import A211384Track21GcdFermat

/-!
# Infinite forbidden progressions of exponents in the power-of-two case
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

def exponentChecks : List (ℕ × ℕ) := [
  (12,4097), (16,65537), (20,1048577), (24,97), (44,6001),
  (68,289), (76,20689), (100,6817), (112,449), (116,59393),
  (144,222529), (152,27361), (164,13121), (196,119969), (200,411457),
  (236,32113), (244,977), (280,4481), (284,2273), (332,203201),
  (424,436129), (452,153697), (604,41089), (628,128129), (652,10433),
  (688,2753), (724,49249), (896,10753), (908,83537)]

def forbiddenExponents : List ℕ := exponentChecks.map Prod.fst

theorem aligned_sieve (h : Aligned n p q l V) (hl : l=2^k)
    (hk : 19≤k) (hd : d∈forbiddenExponents) (z : ℕ) : k≠d*(2*z+1) := by
  intro he
  obtain ⟨⟨w,y⟩,hm,hw⟩ := List.mem_map.mp hd
  change w=d at hw
  subst w
  have ht : (exponentChecks.all fun a =>
      decide (0<a.2 ∧ a.2≤2500000 ∧ a.2∣2^a.1+1 ∧
        ¬(table5 (2^19)).Coprime (table5 a.2)))=true := by decide +kernel
  have h₀ := of_decide_eq_true (List.all_eq_true.mp ht (d,y) hm)
  dsimp only at h₀
  obtain ⟨hy,hy',hh,h₁⟩ := h₀
  rw [table_eq _ (by decide) (by decide),table_eq y hy hy'] at h₁
  exact h₁ (aligned_odd_test h hl hk hh he)

theorem aligned_exponent_options (h : Aligned n p q l V) (hl : l=2^k)
    (hk : 0<k) : k=1 ∨ k=2 ∨ k=4 ∨ k=8 ∨ k=16 ∨
      (28≤k ∧ 4∣k ∧ (16∣k → 32∣k) ∧ ∀ d∈forbiddenExponents, ∀ z, k≠d*(2*z+1)) := by
  by_cases hh : k≤2
  · omega
  have h₀ := aligned_exponent h hl (by omega)
  by_cases ht : k≤18
  · have h₁ : k≠12 := by
      intro he
      have h₂ := aligned_odd_test h hl (by omega : 2≤k) (d:=12) (z:=0) (y:=4097)
        (by decide) (by omega)
      rw [←table_eq 4097 (by decide) (by decide)] at h₂
      exact (by decide +kernel : ¬(a (2^2)).Coprime (table5 4097)) h₂
    omega
  have h₁ := aligned_sieve h hl (by omega) (d:=16) (by decide) (k/32)
  have h₂ := aligned_sieve h hl (by omega) (d:=20) (by decide) 0
  have h₃ := aligned_sieve h hl (by omega) (d:=24) (by decide) 0
  exact .inr (.inr (.inr (.inr (.inr ⟨by omega,h₀,by omega,
    fun _ hd => aligned_sieve h hl (by omega) hd⟩))))

end A211384Track20
#print axioms A211384Track20.aligned_sieve
#print axioms A211384Track20.aligned_exponent_options
