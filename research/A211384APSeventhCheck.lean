import A211384APSeventhBatch0
import A211384APSeventhBatch700
import A211384APSeventhBatch1400
import A211384APSeventhBatch2100

/-!
# Interpolation along the two grids
-/
noncomputable section
namespace A211384AP
open A211384Short
namespace Seventh
open Four (part twist)
set_option maxHeartbeats 35000000
set_option maxRecDepth 22000

theorem grid {j : ℕ} (h : 6*j<16800) :
    passes (6*j) ∧ (7*j<16800 → passes (7*j)) := by
  by_cases h0 : j < 100
  · have hh := sample_0 ⟨j-0,by omega⟩
    change (passes (6*(0+(j-0))) && passes (7*(0+(j-0)))) = true at hh
    rw [show 0+(j-0)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h100 : j < 200
  · have hh := sample_100 ⟨j-100,by omega⟩
    change (passes (6*(100+(j-100))) && passes (7*(100+(j-100)))) = true at hh
    rw [show 100+(j-100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h200 : j < 300
  · have hh := sample_200 ⟨j-200,by omega⟩
    change (passes (6*(200+(j-200))) && passes (7*(200+(j-200)))) = true at hh
    rw [show 200+(j-200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h300 : j < 400
  · have hh := sample_300 ⟨j-300,by omega⟩
    change (passes (6*(300+(j-300))) && passes (7*(300+(j-300)))) = true at hh
    rw [show 300+(j-300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h400 : j < 500
  · have hh := sample_400 ⟨j-400,by omega⟩
    change (passes (6*(400+(j-400))) && passes (7*(400+(j-400)))) = true at hh
    rw [show 400+(j-400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h500 : j < 600
  · have hh := sample_500 ⟨j-500,by omega⟩
    change (passes (6*(500+(j-500))) && passes (7*(500+(j-500)))) = true at hh
    rw [show 500+(j-500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h600 : j < 700
  · have hh := sample_600 ⟨j-600,by omega⟩
    change (passes (6*(600+(j-600))) && passes (7*(600+(j-600)))) = true at hh
    rw [show 600+(j-600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h700 : j < 800
  · have hh := sample_700 ⟨j-700,by omega⟩
    change (passes (6*(700+(j-700))) && passes (7*(700+(j-700)))) = true at hh
    rw [show 700+(j-700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h800 : j < 900
  · have hh := sample_800 ⟨j-800,by omega⟩
    change (passes (6*(800+(j-800))) && passes (7*(800+(j-800)))) = true at hh
    rw [show 800+(j-800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h900 : j < 1000
  · have hh := sample_900 ⟨j-900,by omega⟩
    change (passes (6*(900+(j-900))) && passes (7*(900+(j-900)))) = true at hh
    rw [show 900+(j-900)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1000 : j < 1100
  · have hh := sample_1000 ⟨j-1000,by omega⟩
    change (passes (6*(1000+(j-1000))) && passes (7*(1000+(j-1000)))) = true at hh
    rw [show 1000+(j-1000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1100 : j < 1200
  · have hh := sample_1100 ⟨j-1100,by omega⟩
    change (passes (6*(1100+(j-1100))) && passes (7*(1100+(j-1100)))) = true at hh
    rw [show 1100+(j-1100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1200 : j < 1300
  · have hh := sample_1200 ⟨j-1200,by omega⟩
    change (passes (6*(1200+(j-1200))) && passes (7*(1200+(j-1200)))) = true at hh
    rw [show 1200+(j-1200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1300 : j < 1400
  · have hh := sample_1300 ⟨j-1300,by omega⟩
    change (passes (6*(1300+(j-1300))) && passes (7*(1300+(j-1300)))) = true at hh
    rw [show 1300+(j-1300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1400 : j < 1500
  · have hh := sample_1400 ⟨j-1400,by omega⟩
    change (passes (6*(1400+(j-1400))) && passes (7*(1400+(j-1400)))) = true at hh
    rw [show 1400+(j-1400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1500 : j < 1600
  · have hh := sample_1500 ⟨j-1500,by omega⟩
    change (passes (6*(1500+(j-1500))) && passes (7*(1500+(j-1500)))) = true at hh
    rw [show 1500+(j-1500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1600 : j < 1700
  · have hh := sample_1600 ⟨j-1600,by omega⟩
    change (passes (6*(1600+(j-1600))) && passes (7*(1600+(j-1600)))) = true at hh
    rw [show 1600+(j-1600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1700 : j < 1800
  · have hh := sample_1700 ⟨j-1700,by omega⟩
    change (passes (6*(1700+(j-1700))) && passes (7*(1700+(j-1700)))) = true at hh
    rw [show 1700+(j-1700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1800 : j < 1900
  · have hh := sample_1800 ⟨j-1800,by omega⟩
    change (passes (6*(1800+(j-1800))) && passes (7*(1800+(j-1800)))) = true at hh
    rw [show 1800+(j-1800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h1900 : j < 2000
  · have hh := sample_1900 ⟨j-1900,by omega⟩
    change (passes (6*(1900+(j-1900))) && passes (7*(1900+(j-1900)))) = true at hh
    rw [show 1900+(j-1900)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2000 : j < 2100
  · have hh := sample_2000 ⟨j-2000,by omega⟩
    change (passes (6*(2000+(j-2000))) && passes (7*(2000+(j-2000)))) = true at hh
    rw [show 2000+(j-2000)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2100 : j < 2200
  · have hh := sample_2100 ⟨j-2100,by omega⟩
    change (passes (6*(2100+(j-2100))) && passes (7*(2100+(j-2100)))) = true at hh
    rw [show 2100+(j-2100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2200 : j < 2300
  · have hh := sample_2200 ⟨j-2200,by omega⟩
    change (passes (6*(2200+(j-2200))) && passes (7*(2200+(j-2200)))) = true at hh
    rw [show 2200+(j-2200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2300 : j < 2400
  · have hh := sample_2300 ⟨j-2300,by omega⟩
    change (passes (6*(2300+(j-2300))) && passes (7*(2300+(j-2300)))) = true at hh
    rw [show 2300+(j-2300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h2400 : j < 2500
  · have hh := sample_2400 ⟨j-2400,by omega⟩
    change passes (6*(2400+(j-2400))) = true at hh
    rw [show 2400+(j-2400)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  by_cases h2500 : j < 2600
  · have hh := sample_2500 ⟨j-2500,by omega⟩
    change passes (6*(2500+(j-2500))) = true at hh
    rw [show 2500+(j-2500)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  by_cases h2600 : j < 2700
  · have hh := sample_2600 ⟨j-2600,by omega⟩
    change passes (6*(2600+(j-2600))) = true at hh
    rw [show 2600+(j-2600)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  have hh := sample_2700 ⟨j-2700,by omega⟩
  change passes (6*(2700+(j-2700))) = true at hh
  rw [show 2700+(j-2700)=j by omega] at hh
  exact ⟨hh,fun hj => by omega⟩

theorem agree {n m : ℕ} {L : Rows} (h : valid L)
    (h₁ : n/6=m/6) (h₂ : n/7=m/7) :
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

theorem checked : Cert twist 7 6 16800 100000 plus minus up down := by
  intro n hn
  have he : ∃ t, passes t ∧ n/6=t/6 ∧ n/7=t/7 := by
    by_cases h : 6*(n/6)≤7*(n/7)
    · exact ⟨7*(n/7),(grid (j:=n/7) (by omega)).2 (by omega),by omega,by omega⟩
    exact ⟨6*(n/6),(grid (j:=n/6) (by omega)).1,by omega,by omega⟩
  obtain ⟨t,ht,h₁,h₂⟩ := he
  have h₃ : (6≤n ∧ n<7) ↔ 6≤t ∧ t<7 := by omega
  change dots n plus + terms part n up ≤ dots n minus + terms part n down ∧
    dots n plus + terms part n down ≤ dots n minus + terms part n up +
      (if 6≤n ∧ n<7 then 100000 else 0)
  rw [(agree good.1 h₁ h₂).1,(agree good.2.1 h₁ h₂).1,(agree good.2.2.1 h₁ h₂).2,
    (agree good.2.2.2 h₁ h₂).2,if_congr h₃ rfl rfl]
  exact of_decide_eq_true ht

end Seventh
end A211384AP
#print axioms A211384AP.Seventh.good
#print axioms A211384AP.Seventh.checked
