import A211384ShortBatch0
import A211384ShortBatch1000
import A211384ShortBatch2000
import A211384ShortBatch3000

/-!
# Interpolating between changes of the two floor functions
-/
noncomputable section
namespace A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem grid_test {j : ℕ} (h : j<4000) :
    passes (17*j) ∧ (j < 3750 → passes (19*j)) := by
  by_cases h0 : j < 250
  · have hh := sample_0 ⟨j-0,by omega⟩
    change (passes (17*(0+(j-0))) && passes (19*(0+(j-0)))) = true at hh
    rw [show 0+(j-0)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1 : j < 500
  · have hh := sample_250 ⟨j-250,by omega⟩
    change (passes (17*(250+(j-250))) && passes (19*(250+(j-250)))) = true at hh
    rw [show 250+(j-250)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2 : j < 750
  · have hh := sample_500 ⟨j-500,by omega⟩
    change (passes (17*(500+(j-500))) && passes (19*(500+(j-500)))) = true at hh
    rw [show 500+(j-500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3 : j < 1000
  · have hh := sample_750 ⟨j-750,by omega⟩
    change (passes (17*(750+(j-750))) && passes (19*(750+(j-750)))) = true at hh
    rw [show 750+(j-750)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4 : j < 1250
  · have hh := sample_1000 ⟨j-1000,by omega⟩
    change (passes (17*(1000+(j-1000))) && passes (19*(1000+(j-1000)))) = true at hh
    rw [show 1000+(j-1000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h5 : j < 1500
  · have hh := sample_1250 ⟨j-1250,by omega⟩
    change (passes (17*(1250+(j-1250))) && passes (19*(1250+(j-1250)))) = true at hh
    rw [show 1250+(j-1250)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h6 : j < 1750
  · have hh := sample_1500 ⟨j-1500,by omega⟩
    change (passes (17*(1500+(j-1500))) && passes (19*(1500+(j-1500)))) = true at hh
    rw [show 1500+(j-1500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h7 : j < 2000
  · have hh := sample_1750 ⟨j-1750,by omega⟩
    change (passes (17*(1750+(j-1750))) && passes (19*(1750+(j-1750)))) = true at hh
    rw [show 1750+(j-1750)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h8 : j < 2250
  · have hh := sample_2000 ⟨j-2000,by omega⟩
    change (passes (17*(2000+(j-2000))) && passes (19*(2000+(j-2000)))) = true at hh
    rw [show 2000+(j-2000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h9 : j < 2500
  · have hh := sample_2250 ⟨j-2250,by omega⟩
    change (passes (17*(2250+(j-2250))) && passes (19*(2250+(j-2250)))) = true at hh
    rw [show 2250+(j-2250)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h10 : j < 2750
  · have hh := sample_2500 ⟨j-2500,by omega⟩
    change (passes (17*(2500+(j-2500))) && passes (19*(2500+(j-2500)))) = true at hh
    rw [show 2500+(j-2500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h11 : j < 3000
  · have hh := sample_2750 ⟨j-2750,by omega⟩
    change (passes (17*(2750+(j-2750))) && passes (19*(2750+(j-2750)))) = true at hh
    rw [show 2750+(j-2750)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h12 : j < 3250
  · have hh := sample_3000 ⟨j-3000,by omega⟩
    change (passes (17*(3000+(j-3000))) && passes (19*(3000+(j-3000)))) = true at hh
    rw [show 3000+(j-3000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h13 : j < 3500
  · have hh := sample_3250 ⟨j-3250,by omega⟩
    change (passes (17*(3250+(j-3250))) && passes (19*(3250+(j-3250)))) = true at hh
    rw [show 3250+(j-3250)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h14 : j < 3750
  · have hh := sample_3500 ⟨j-3500,by omega⟩
    change (passes (17*(3500+(j-3500))) && passes (19*(3500+(j-3500)))) = true at hh
    rw [show 3500+(j-3500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  have hh := sample_3750 ⟨j-3750,by omega⟩
  change passes (17*(3750+(j-3750)))=true at hh
  rw [show 3750+(j-3750)=j by omega] at hh
  exact ⟨hh,fun hj => by omega⟩

theorem kernel_bound {n : ℕ} (hn : n<68000) :
    dots n plus ≤ dots n minus + (if 0 < n/17 ∧ n/19=0 then 10000 else 0) := by
  have he : ∃ t, passes t ∧ n/17=t/17 ∧ n/19=t/19 := by
    by_cases h : 17*(n/17)≤19*(n/19)
    · exact ⟨19*(n/19),(grid_test (j:=n/19) (by omega)).2 (by omega),by omega,by omega⟩
    exact ⟨17*(n/17),(grid_test (j:=n/17) (by omega)).1,by omega,by omega⟩
  obtain ⟨t,ht,h₁,h₂⟩ := he
  rw [dots_same good.1 h₁ h₂,dots_same good.2 h₁ h₂,h₁,h₂]
  exact of_decide_eq_true ht

end A211384Short
#print axioms A211384Short.grid_test
#print axioms A211384Short.kernel_bound
