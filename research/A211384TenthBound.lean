import A211384TenthBatch0
import A211384TenthBatch1000
import A211384TenthBatch2000
import A211384TenthBatch3000

/-!
# Interpolating between changes of the two floor functions
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem grid_test {j : ℕ} (h : j<3500) :
    passes (9*j) ∧ (j < 3250 → passes (10*j)) := by
  by_cases h0 : j < 250
  · have hh := sample_0 ⟨j-0,by omega⟩
    change (passes (9*(0+(j-0))) && passes (10*(0+(j-0)))) = true at hh
    rw [show 0+(j-0)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1 : j < 500
  · have hh := sample_250 ⟨j-250,by omega⟩
    change (passes (9*(250+(j-250))) && passes (10*(250+(j-250)))) = true at hh
    rw [show 250+(j-250)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2 : j < 750
  · have hh := sample_500 ⟨j-500,by omega⟩
    change (passes (9*(500+(j-500))) && passes (10*(500+(j-500)))) = true at hh
    rw [show 500+(j-500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3 : j < 1000
  · have hh := sample_750 ⟨j-750,by omega⟩
    change (passes (9*(750+(j-750))) && passes (10*(750+(j-750)))) = true at hh
    rw [show 750+(j-750)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4 : j < 1250
  · have hh := sample_1000 ⟨j-1000,by omega⟩
    change (passes (9*(1000+(j-1000))) && passes (10*(1000+(j-1000)))) = true at hh
    rw [show 1000+(j-1000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h5 : j < 1500
  · have hh := sample_1250 ⟨j-1250,by omega⟩
    change (passes (9*(1250+(j-1250))) && passes (10*(1250+(j-1250)))) = true at hh
    rw [show 1250+(j-1250)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h6 : j < 1750
  · have hh := sample_1500 ⟨j-1500,by omega⟩
    change (passes (9*(1500+(j-1500))) && passes (10*(1500+(j-1500)))) = true at hh
    rw [show 1500+(j-1500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h7 : j < 2000
  · have hh := sample_1750 ⟨j-1750,by omega⟩
    change (passes (9*(1750+(j-1750))) && passes (10*(1750+(j-1750)))) = true at hh
    rw [show 1750+(j-1750)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h8 : j < 2250
  · have hh := sample_2000 ⟨j-2000,by omega⟩
    change (passes (9*(2000+(j-2000))) && passes (10*(2000+(j-2000)))) = true at hh
    rw [show 2000+(j-2000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h9 : j < 2500
  · have hh := sample_2250 ⟨j-2250,by omega⟩
    change (passes (9*(2250+(j-2250))) && passes (10*(2250+(j-2250)))) = true at hh
    rw [show 2250+(j-2250)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h10 : j < 2750
  · have hh := sample_2500 ⟨j-2500,by omega⟩
    change (passes (9*(2500+(j-2500))) && passes (10*(2500+(j-2500)))) = true at hh
    rw [show 2500+(j-2500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h11 : j < 3000
  · have hh := sample_2750 ⟨j-2750,by omega⟩
    change (passes (9*(2750+(j-2750))) && passes (10*(2750+(j-2750)))) = true at hh
    rw [show 2750+(j-2750)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h12 : j < 3250
  · have hh := sample_3000 ⟨j-3000,by omega⟩
    change (passes (9*(3000+(j-3000))) && passes (10*(3000+(j-3000)))) = true at hh
    rw [show 3000+(j-3000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  have hh := sample_3250 ⟨j-3250,by omega⟩
  change passes (9*(3250+(j-3250)))=true at hh
  rw [show 3250+(j-3250)=j by omega] at hh
  exact ⟨hh,fun hj => by omega⟩

theorem kernel_bound {n : ℕ} (hn : n<31500) :
    dots n plus ≤ dots n minus + (if 0 < n/9 ∧ n/10=0 then 10000 else 0) := by
  have he : ∃ t, passes t ∧ n/9=t/9 ∧ n/10=t/10 := by
    by_cases h : 9*(n/9)≤10*(n/10)
    · exact ⟨10*(n/10),(grid_test (j:=n/10) (by omega)).2 (by omega),by omega,by omega⟩
    exact ⟨9*(n/9),(grid_test (j:=n/9) (by omega)).1,by omega,by omega⟩
  obtain ⟨t,ht,h₁,h₂⟩ := he
  rw [dots_same good.1 h₁ h₂,dots_same good.2 h₁ h₂,h₁,h₂]
  exact of_decide_eq_true ht

end A211384Tenth
#print axioms A211384Tenth.grid_test
#print axioms A211384Tenth.kernel_bound
