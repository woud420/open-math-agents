import A211384APFourData

/-!
# The two character inequalities on the full finite interval
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

namespace Four

def valid : Rows → Bool
  | [] => true
  | (d,_)::L => decide (5∣d ∨ 6∣d) && valid L

theorem good : valid plus ∧ valid minus ∧ valid up ∧ valid down := by decide +kernel

set_option maxHeartbeats 20000000

theorem sample_0 : ∀ n : Fin 100,
    passes (5*(0+n.val)) && passes (6*(0+n.val)) := by decide +kernel

theorem sample_100 : ∀ n : Fin 100,
    passes (5*(100+n.val)) && passes (6*(100+n.val)) := by decide +kernel

theorem sample_200 : ∀ n : Fin 100,
    passes (5*(200+n.val)) && passes (6*(200+n.val)) := by decide +kernel

theorem sample_300 : ∀ n : Fin 100,
    passes (5*(300+n.val)) && passes (6*(300+n.val)) := by decide +kernel

theorem sample_400 : ∀ n : Fin 100,
    passes (5*(400+n.val)) && passes (6*(400+n.val)) := by decide +kernel

theorem sample_500 : ∀ n : Fin 100,
    passes (5*(500+n.val)) && passes (6*(500+n.val)) := by decide +kernel

theorem sample_600 : ∀ n : Fin 100,
    passes (5*(600+n.val)) && passes (6*(600+n.val)) := by decide +kernel

theorem sample_700 : ∀ n : Fin 100,
    passes (5*(700+n.val)) && passes (6*(700+n.val)) := by decide +kernel

theorem sample_800 : ∀ n : Fin 100,
    passes (5*(800+n.val)) && passes (6*(800+n.val)) := by decide +kernel

theorem sample_900 : ∀ n : Fin 100,
    passes (5*(900+n.val)) := by decide +kernel

theorem sample_1000 : ∀ n : Fin 100,
    passes (5*(1000+n.val)) := by decide +kernel

theorem grid {j : ℕ} (h : j<1080) :
    passes (5*j) ∧ (j<900 → passes (6*j)) := by
  by_cases h0 : j < 100
  · have hh := sample_0 ⟨j-0,by omega⟩
    change (passes (5*(0+(j-0))) && passes (6*(0+(j-0)))) = true at hh
    rw [show 0+(j-0)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h100 : j < 200
  · have hh := sample_100 ⟨j-100,by omega⟩
    change (passes (5*(100+(j-100))) && passes (6*(100+(j-100)))) = true at hh
    rw [show 100+(j-100)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h200 : j < 300
  · have hh := sample_200 ⟨j-200,by omega⟩
    change (passes (5*(200+(j-200))) && passes (6*(200+(j-200)))) = true at hh
    rw [show 200+(j-200)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h300 : j < 400
  · have hh := sample_300 ⟨j-300,by omega⟩
    change (passes (5*(300+(j-300))) && passes (6*(300+(j-300)))) = true at hh
    rw [show 300+(j-300)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h400 : j < 500
  · have hh := sample_400 ⟨j-400,by omega⟩
    change (passes (5*(400+(j-400))) && passes (6*(400+(j-400)))) = true at hh
    rw [show 400+(j-400)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h500 : j < 600
  · have hh := sample_500 ⟨j-500,by omega⟩
    change (passes (5*(500+(j-500))) && passes (6*(500+(j-500)))) = true at hh
    rw [show 500+(j-500)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h600 : j < 700
  · have hh := sample_600 ⟨j-600,by omega⟩
    change (passes (5*(600+(j-600))) && passes (6*(600+(j-600)))) = true at hh
    rw [show 600+(j-600)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h700 : j < 800
  · have hh := sample_700 ⟨j-700,by omega⟩
    change (passes (5*(700+(j-700))) && passes (6*(700+(j-700)))) = true at hh
    rw [show 700+(j-700)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h800 : j < 900
  · have hh := sample_800 ⟨j-800,by omega⟩
    change (passes (5*(800+(j-800))) && passes (6*(800+(j-800)))) = true at hh
    rw [show 800+(j-800)=j by omega,Bool.and_eq_true] at hh
    exact ⟨hh.1,fun _ => hh.2⟩
  by_cases h900 : j < 1000
  · have hh := sample_900 ⟨j-900,by omega⟩
    change passes (5*(900+(j-900))) = true at hh
    rw [show 900+(j-900)=j by omega] at hh
    exact ⟨hh,fun hj => by omega⟩
  have hh := sample_1000 ⟨j-1000,by omega⟩
  change passes (5*(1000+(j-1000))) = true at hh
  rw [show 1000+(j-1000)=j by omega] at hh
  exact ⟨hh,fun hj => by omega⟩

theorem agree {n m : ℕ} {L : Rows} (h : valid L)
    (h₁ : n/5=m/5) (h₂ : n/6=m/6) :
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

theorem checked : Cert twist 6 5 5400 100000 plus minus up down := by
  intro n hn
  have he : ∃ t, passes t ∧ n/5=t/5 ∧ n/6=t/6 := by
    by_cases h : 5*(n/5)≤6*(n/6)
    · exact ⟨6*(n/6),(grid (j:=n/6) (by omega)).2 (by omega),by omega,by omega⟩
    exact ⟨5*(n/5),(grid (j:=n/5) (by omega)).1,by omega,by omega⟩
  obtain ⟨t,ht,h₁,h₂⟩ := he
  have h₃ : (5≤n ∧ n<6) ↔ 5≤t ∧ t<6 := by omega
  change dots n plus + terms part n up ≤ dots n minus + terms part n down ∧
    dots n plus + terms part n down ≤ dots n minus + terms part n up +
      (if 5≤n ∧ n<6 then 100000 else 0)
  rw [(agree good.1 h₁ h₂).1,(agree good.2.1 h₁ h₂).1,(agree good.2.2.1 h₁ h₂).2,
    (agree good.2.2.2 h₁ h₂).2,if_congr h₃ rfl rfl]
  exact of_decide_eq_true ht

end Four
end A211384AP
#print axioms A211384AP.Four.good
#print axioms A211384AP.Four.checked
