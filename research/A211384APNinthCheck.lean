import A211384APNinthBatch0
import A211384APNinthBatch700
import A211384APNinthBatch1400
import A211384APNinthBatch2100
import A211384APNinthBatch2800
import A211384APNinthBatch3500
import A211384APNinthBatch4200
import A211384APNinthBatch4900

/-!
# Interpolation along the two grids
-/
noncomputable section
namespace A211384AP
open A211384Short
namespace Ninth
open Three (part twist)
set_option maxHeartbeats 35000000
set_option maxRecDepth 22000

theorem grid {j : ℕ} (h : 8*j<44800) :
    passes (8*j) ∧ (9*j<44800 → passes (9*j)) := by
  by_cases h0 : j < 100
  · have hh := sample_0 ⟨j-0,by omega⟩
    change (passes (8*(0+(j-0))) && passes (9*(0+(j-0)))) = true at hh
    rw [show 0+(j-0)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h100 : j < 200
  · have hh := sample_100 ⟨j-100,by omega⟩
    change (passes (8*(100+(j-100))) && passes (9*(100+(j-100)))) = true at hh
    rw [show 100+(j-100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h200 : j < 300
  · have hh := sample_200 ⟨j-200,by omega⟩
    change (passes (8*(200+(j-200))) && passes (9*(200+(j-200)))) = true at hh
    rw [show 200+(j-200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h300 : j < 400
  · have hh := sample_300 ⟨j-300,by omega⟩
    change (passes (8*(300+(j-300))) && passes (9*(300+(j-300)))) = true at hh
    rw [show 300+(j-300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h400 : j < 500
  · have hh := sample_400 ⟨j-400,by omega⟩
    change (passes (8*(400+(j-400))) && passes (9*(400+(j-400)))) = true at hh
    rw [show 400+(j-400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h500 : j < 600
  · have hh := sample_500 ⟨j-500,by omega⟩
    change (passes (8*(500+(j-500))) && passes (9*(500+(j-500)))) = true at hh
    rw [show 500+(j-500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h600 : j < 700
  · have hh := sample_600 ⟨j-600,by omega⟩
    change (passes (8*(600+(j-600))) && passes (9*(600+(j-600)))) = true at hh
    rw [show 600+(j-600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h700 : j < 800
  · have hh := sample_700 ⟨j-700,by omega⟩
    change (passes (8*(700+(j-700))) && passes (9*(700+(j-700)))) = true at hh
    rw [show 700+(j-700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h800 : j < 900
  · have hh := sample_800 ⟨j-800,by omega⟩
    change (passes (8*(800+(j-800))) && passes (9*(800+(j-800)))) = true at hh
    rw [show 800+(j-800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h900 : j < 1000
  · have hh := sample_900 ⟨j-900,by omega⟩
    change (passes (8*(900+(j-900))) && passes (9*(900+(j-900)))) = true at hh
    rw [show 900+(j-900)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1000 : j < 1100
  · have hh := sample_1000 ⟨j-1000,by omega⟩
    change (passes (8*(1000+(j-1000))) && passes (9*(1000+(j-1000)))) = true at hh
    rw [show 1000+(j-1000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1100 : j < 1200
  · have hh := sample_1100 ⟨j-1100,by omega⟩
    change (passes (8*(1100+(j-1100))) && passes (9*(1100+(j-1100)))) = true at hh
    rw [show 1100+(j-1100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1200 : j < 1300
  · have hh := sample_1200 ⟨j-1200,by omega⟩
    change (passes (8*(1200+(j-1200))) && passes (9*(1200+(j-1200)))) = true at hh
    rw [show 1200+(j-1200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1300 : j < 1400
  · have hh := sample_1300 ⟨j-1300,by omega⟩
    change (passes (8*(1300+(j-1300))) && passes (9*(1300+(j-1300)))) = true at hh
    rw [show 1300+(j-1300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1400 : j < 1500
  · have hh := sample_1400 ⟨j-1400,by omega⟩
    change (passes (8*(1400+(j-1400))) && passes (9*(1400+(j-1400)))) = true at hh
    rw [show 1400+(j-1400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1500 : j < 1600
  · have hh := sample_1500 ⟨j-1500,by omega⟩
    change (passes (8*(1500+(j-1500))) && passes (9*(1500+(j-1500)))) = true at hh
    rw [show 1500+(j-1500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1600 : j < 1700
  · have hh := sample_1600 ⟨j-1600,by omega⟩
    change (passes (8*(1600+(j-1600))) && passes (9*(1600+(j-1600)))) = true at hh
    rw [show 1600+(j-1600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1700 : j < 1800
  · have hh := sample_1700 ⟨j-1700,by omega⟩
    change (passes (8*(1700+(j-1700))) && passes (9*(1700+(j-1700)))) = true at hh
    rw [show 1700+(j-1700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1800 : j < 1900
  · have hh := sample_1800 ⟨j-1800,by omega⟩
    change (passes (8*(1800+(j-1800))) && passes (9*(1800+(j-1800)))) = true at hh
    rw [show 1800+(j-1800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1900 : j < 2000
  · have hh := sample_1900 ⟨j-1900,by omega⟩
    change (passes (8*(1900+(j-1900))) && passes (9*(1900+(j-1900)))) = true at hh
    rw [show 1900+(j-1900)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2000 : j < 2100
  · have hh := sample_2000 ⟨j-2000,by omega⟩
    change (passes (8*(2000+(j-2000))) && passes (9*(2000+(j-2000)))) = true at hh
    rw [show 2000+(j-2000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2100 : j < 2200
  · have hh := sample_2100 ⟨j-2100,by omega⟩
    change (passes (8*(2100+(j-2100))) && passes (9*(2100+(j-2100)))) = true at hh
    rw [show 2100+(j-2100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2200 : j < 2300
  · have hh := sample_2200 ⟨j-2200,by omega⟩
    change (passes (8*(2200+(j-2200))) && passes (9*(2200+(j-2200)))) = true at hh
    rw [show 2200+(j-2200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2300 : j < 2400
  · have hh := sample_2300 ⟨j-2300,by omega⟩
    change (passes (8*(2300+(j-2300))) && passes (9*(2300+(j-2300)))) = true at hh
    rw [show 2300+(j-2300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2400 : j < 2500
  · have hh := sample_2400 ⟨j-2400,by omega⟩
    change (passes (8*(2400+(j-2400))) && passes (9*(2400+(j-2400)))) = true at hh
    rw [show 2400+(j-2400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2500 : j < 2600
  · have hh := sample_2500 ⟨j-2500,by omega⟩
    change (passes (8*(2500+(j-2500))) && passes (9*(2500+(j-2500)))) = true at hh
    rw [show 2500+(j-2500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2600 : j < 2700
  · have hh := sample_2600 ⟨j-2600,by omega⟩
    change (passes (8*(2600+(j-2600))) && passes (9*(2600+(j-2600)))) = true at hh
    rw [show 2600+(j-2600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2700 : j < 2800
  · have hh := sample_2700 ⟨j-2700,by omega⟩
    change (passes (8*(2700+(j-2700))) && passes (9*(2700+(j-2700)))) = true at hh
    rw [show 2700+(j-2700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2800 : j < 2900
  · have hh := sample_2800 ⟨j-2800,by omega⟩
    change (passes (8*(2800+(j-2800))) && passes (9*(2800+(j-2800)))) = true at hh
    rw [show 2800+(j-2800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2900 : j < 3000
  · have hh := sample_2900 ⟨j-2900,by omega⟩
    change (passes (8*(2900+(j-2900))) && passes (9*(2900+(j-2900)))) = true at hh
    rw [show 2900+(j-2900)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3000 : j < 3100
  · have hh := sample_3000 ⟨j-3000,by omega⟩
    change (passes (8*(3000+(j-3000))) && passes (9*(3000+(j-3000)))) = true at hh
    rw [show 3000+(j-3000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3100 : j < 3200
  · have hh := sample_3100 ⟨j-3100,by omega⟩
    change (passes (8*(3100+(j-3100))) && passes (9*(3100+(j-3100)))) = true at hh
    rw [show 3100+(j-3100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3200 : j < 3300
  · have hh := sample_3200 ⟨j-3200,by omega⟩
    change (passes (8*(3200+(j-3200))) && passes (9*(3200+(j-3200)))) = true at hh
    rw [show 3200+(j-3200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3300 : j < 3400
  · have hh := sample_3300 ⟨j-3300,by omega⟩
    change (passes (8*(3300+(j-3300))) && passes (9*(3300+(j-3300)))) = true at hh
    rw [show 3300+(j-3300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3400 : j < 3500
  · have hh := sample_3400 ⟨j-3400,by omega⟩
    change (passes (8*(3400+(j-3400))) && passes (9*(3400+(j-3400)))) = true at hh
    rw [show 3400+(j-3400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3500 : j < 3600
  · have hh := sample_3500 ⟨j-3500,by omega⟩
    change (passes (8*(3500+(j-3500))) && passes (9*(3500+(j-3500)))) = true at hh
    rw [show 3500+(j-3500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3600 : j < 3700
  · have hh := sample_3600 ⟨j-3600,by omega⟩
    change (passes (8*(3600+(j-3600))) && passes (9*(3600+(j-3600)))) = true at hh
    rw [show 3600+(j-3600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3700 : j < 3800
  · have hh := sample_3700 ⟨j-3700,by omega⟩
    change (passes (8*(3700+(j-3700))) && passes (9*(3700+(j-3700)))) = true at hh
    rw [show 3700+(j-3700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3800 : j < 3900
  · have hh := sample_3800 ⟨j-3800,by omega⟩
    change (passes (8*(3800+(j-3800))) && passes (9*(3800+(j-3800)))) = true at hh
    rw [show 3800+(j-3800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h3900 : j < 4000
  · have hh := sample_3900 ⟨j-3900,by omega⟩
    change (passes (8*(3900+(j-3900))) && passes (9*(3900+(j-3900)))) = true at hh
    rw [show 3900+(j-3900)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4000 : j < 4100
  · have hh := sample_4000 ⟨j-4000,by omega⟩
    change (passes (8*(4000+(j-4000))) && passes (9*(4000+(j-4000)))) = true at hh
    rw [show 4000+(j-4000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4100 : j < 4200
  · have hh := sample_4100 ⟨j-4100,by omega⟩
    change (passes (8*(4100+(j-4100))) && passes (9*(4100+(j-4100)))) = true at hh
    rw [show 4100+(j-4100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4200 : j < 4300
  · have hh := sample_4200 ⟨j-4200,by omega⟩
    change (passes (8*(4200+(j-4200))) && passes (9*(4200+(j-4200)))) = true at hh
    rw [show 4200+(j-4200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4300 : j < 4400
  · have hh := sample_4300 ⟨j-4300,by omega⟩
    change (passes (8*(4300+(j-4300))) && passes (9*(4300+(j-4300)))) = true at hh
    rw [show 4300+(j-4300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4400 : j < 4500
  · have hh := sample_4400 ⟨j-4400,by omega⟩
    change (passes (8*(4400+(j-4400))) && passes (9*(4400+(j-4400)))) = true at hh
    rw [show 4400+(j-4400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4500 : j < 4600
  · have hh := sample_4500 ⟨j-4500,by omega⟩
    change (passes (8*(4500+(j-4500))) && passes (9*(4500+(j-4500)))) = true at hh
    rw [show 4500+(j-4500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4600 : j < 4700
  · have hh := sample_4600 ⟨j-4600,by omega⟩
    change (passes (8*(4600+(j-4600))) && passes (9*(4600+(j-4600)))) = true at hh
    rw [show 4600+(j-4600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4700 : j < 4800
  · have hh := sample_4700 ⟨j-4700,by omega⟩
    change (passes (8*(4700+(j-4700))) && passes (9*(4700+(j-4700)))) = true at hh
    rw [show 4700+(j-4700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4800 : j < 4900
  · have hh := sample_4800 ⟨j-4800,by omega⟩
    change (passes (8*(4800+(j-4800))) && passes (9*(4800+(j-4800)))) = true at hh
    rw [show 4800+(j-4800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h4900 : j < 5000
  · have hh := sample_4900 ⟨j-4900,by omega⟩
    change (passes (8*(4900+(j-4900))) && passes (9*(4900+(j-4900)))) = true at hh
    rw [show 4900+(j-4900)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h5000 : j < 5100
  · have hh := sample_5000 ⟨j-5000,by omega⟩
    change passes (8*(5000+(j-5000))) = true at hh
    rw [show 5000+(j-5000)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  by_cases h5100 : j < 5200
  · have hh := sample_5100 ⟨j-5100,by omega⟩
    change passes (8*(5100+(j-5100))) = true at hh
    rw [show 5100+(j-5100)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  by_cases h5200 : j < 5300
  · have hh := sample_5200 ⟨j-5200,by omega⟩
    change passes (8*(5200+(j-5200))) = true at hh
    rw [show 5200+(j-5200)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  by_cases h5300 : j < 5400
  · have hh := sample_5300 ⟨j-5300,by omega⟩
    change passes (8*(5300+(j-5300))) = true at hh
    rw [show 5300+(j-5300)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  by_cases h5400 : j < 5500
  · have hh := sample_5400 ⟨j-5400,by omega⟩
    change passes (8*(5400+(j-5400))) = true at hh
    rw [show 5400+(j-5400)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  have hh := sample_5500 ⟨j-5500,by omega⟩
  change passes (8*(5500+(j-5500))) = true at hh
  rw [show 5500+(j-5500)=j by omega] at hh
  exact ⟨hh,fun hj => by omega⟩

theorem agree {n m : ℕ} {L : Rows} (h : valid L)
    (h₁ : n/8=m/8) (h₂ : n/9=m/9) :
    dots n L=dots m L ∧ terms part n L=terms part m L := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    have hs : n/d=m/d := by
      rcases h.1 with ⟨r,rfl⟩|⟨r,rfl⟩ <;>
        rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] <;> first | rw [h₁] | rw [h₂]
    rw [dots,dots,terms,terms,hs,(ih h.2).1,(ih h.2).2]
    exact ⟨rfl,rfl⟩

theorem checked : Cert twist 9 8 44800 100000 plus minus up down := by
  intro n hn
  have he : ∃ t, passes t ∧ n/8=t/8 ∧ n/9=t/9 := by
    by_cases h : 8*(n/8)≤9*(n/9)
    · exact ⟨9*(n/9),(grid (j:=n/9) (by omega)).2 (by omega),by omega,by omega⟩
    exact ⟨8*(n/8),(grid (j:=n/8) (by omega)).1,by omega,by omega⟩
  obtain ⟨t,ht,h₁,h₂⟩ := he
  have h₃ : (8≤n ∧ n<9) ↔ 8≤t ∧ t<9 := by omega
  change dots n plus + terms part n up ≤ dots n minus + terms part n down ∧
    dots n plus + terms part n down ≤ dots n minus + terms part n up +
      (if 8≤n ∧ n<9 then 100000 else 0)
  rw [(agree good.1 h₁ h₂).1,(agree good.2.1 h₁ h₂).1,(agree good.2.2.1 h₁ h₂).2,
    (agree good.2.2.2 h₁ h₂).2,if_congr h₃ rfl rfl]
  exact of_decide_eq_true ht

end Ninth
end A211384AP
#print axioms A211384AP.Ninth.good
#print axioms A211384AP.Ninth.checked
