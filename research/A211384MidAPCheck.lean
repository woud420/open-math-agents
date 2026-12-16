import A211384MidAPBatch0
import A211384MidAPBatch800
import A211384MidAPBatch1600
import A211384MidAPBatch2400
import A211384MidAPBatch3200
import A211384MidAPBatch4000
import A211384MidAPBatch4800
import A211384MidAPBatch5600
import A211384MidAPBatch6400
import A211384MidAPBatch7200

/-!
# Interpolation across both denominator grids
-/
noncomputable section
namespace A211384AP
open A211384Short
namespace MidAP
open Three (part twist)
set_option maxHeartbeats 35000000
set_option maxRecDepth 22000

private theorem both {j k : ℕ}
    (hs : ∀ n : Fin 100, passes (9*(k+n.val)) && passes (10*(k+n.val)))
    (hl : k≤j) (hu : j<k+100) :
    passes (9*j) ∧ (10*j<71100 → passes (10*j)) := by
  have hh := hs ⟨j-k,by omega⟩
  change (passes (9*(k+(j-k))) && passes (10*(k+(j-k)))) = true at hh
  rw [Nat.add_sub_of_le hl,Bool.and_eq_true] at hh
  exact ⟨hh.1,fun _ => hh.2⟩

private theorem one {j k : ℕ}
    (hs : ∀ n : Fin 100, passes (9*(k+n.val)))
    (hl : k≤j) (hu : j<k+100) (hk : 7110≤k) :
    passes (9*j) ∧ (10*j<71100 → passes (10*j)) := by
  have hh := hs ⟨j-k,by omega⟩
  change (passes (9*(k+(j-k)))) = true at hh
  rw [Nat.add_sub_of_le hl] at hh
  exact ⟨hh,fun _ => by omega⟩

theorem grid {j : ℕ} (h : 9*j<71100) :
    passes (9*j) ∧ (10*j<71100 → passes (10*j)) := by
  have h0 : 0 ≤ j := Nat.zero_le _
  by_cases h100 : 100 ≤ j
  case neg => exact both sample_0 h0 (lt_of_not_ge h100)
  by_cases h200 : 200 ≤ j
  case neg => exact both sample_100 h100 (lt_of_not_ge h200)
  by_cases h300 : 300 ≤ j
  case neg => exact both sample_200 h200 (lt_of_not_ge h300)
  by_cases h400 : 400 ≤ j
  case neg => exact both sample_300 h300 (lt_of_not_ge h400)
  by_cases h500 : 500 ≤ j
  case neg => exact both sample_400 h400 (lt_of_not_ge h500)
  by_cases h600 : 600 ≤ j
  case neg => exact both sample_500 h500 (lt_of_not_ge h600)
  by_cases h700 : 700 ≤ j
  case neg => exact both sample_600 h600 (lt_of_not_ge h700)
  by_cases h800 : 800 ≤ j
  case neg => exact both sample_700 h700 (lt_of_not_ge h800)
  by_cases h900 : 900 ≤ j
  case neg => exact both sample_800 h800 (lt_of_not_ge h900)
  by_cases h1000 : 1000 ≤ j
  case neg => exact both sample_900 h900 (lt_of_not_ge h1000)
  by_cases h1100 : 1100 ≤ j
  case neg => exact both sample_1000 h1000 (lt_of_not_ge h1100)
  by_cases h1200 : 1200 ≤ j
  case neg => exact both sample_1100 h1100 (lt_of_not_ge h1200)
  by_cases h1300 : 1300 ≤ j
  case neg => exact both sample_1200 h1200 (lt_of_not_ge h1300)
  by_cases h1400 : 1400 ≤ j
  case neg => exact both sample_1300 h1300 (lt_of_not_ge h1400)
  by_cases h1500 : 1500 ≤ j
  case neg => exact both sample_1400 h1400 (lt_of_not_ge h1500)
  by_cases h1600 : 1600 ≤ j
  case neg => exact both sample_1500 h1500 (lt_of_not_ge h1600)
  by_cases h1700 : 1700 ≤ j
  case neg => exact both sample_1600 h1600 (lt_of_not_ge h1700)
  by_cases h1800 : 1800 ≤ j
  case neg => exact both sample_1700 h1700 (lt_of_not_ge h1800)
  by_cases h1900 : 1900 ≤ j
  case neg => exact both sample_1800 h1800 (lt_of_not_ge h1900)
  by_cases h2000 : 2000 ≤ j
  case neg => exact both sample_1900 h1900 (lt_of_not_ge h2000)
  by_cases h2100 : 2100 ≤ j
  case neg => exact both sample_2000 h2000 (lt_of_not_ge h2100)
  by_cases h2200 : 2200 ≤ j
  case neg => exact both sample_2100 h2100 (lt_of_not_ge h2200)
  by_cases h2300 : 2300 ≤ j
  case neg => exact both sample_2200 h2200 (lt_of_not_ge h2300)
  by_cases h2400 : 2400 ≤ j
  case neg => exact both sample_2300 h2300 (lt_of_not_ge h2400)
  by_cases h2500 : 2500 ≤ j
  case neg => exact both sample_2400 h2400 (lt_of_not_ge h2500)
  by_cases h2600 : 2600 ≤ j
  case neg => exact both sample_2500 h2500 (lt_of_not_ge h2600)
  by_cases h2700 : 2700 ≤ j
  case neg => exact both sample_2600 h2600 (lt_of_not_ge h2700)
  by_cases h2800 : 2800 ≤ j
  case neg => exact both sample_2700 h2700 (lt_of_not_ge h2800)
  by_cases h2900 : 2900 ≤ j
  case neg => exact both sample_2800 h2800 (lt_of_not_ge h2900)
  by_cases h3000 : 3000 ≤ j
  case neg => exact both sample_2900 h2900 (lt_of_not_ge h3000)
  by_cases h3100 : 3100 ≤ j
  case neg => exact both sample_3000 h3000 (lt_of_not_ge h3100)
  by_cases h3200 : 3200 ≤ j
  case neg => exact both sample_3100 h3100 (lt_of_not_ge h3200)
  by_cases h3300 : 3300 ≤ j
  case neg => exact both sample_3200 h3200 (lt_of_not_ge h3300)
  by_cases h3400 : 3400 ≤ j
  case neg => exact both sample_3300 h3300 (lt_of_not_ge h3400)
  by_cases h3500 : 3500 ≤ j
  case neg => exact both sample_3400 h3400 (lt_of_not_ge h3500)
  by_cases h3600 : 3600 ≤ j
  case neg => exact both sample_3500 h3500 (lt_of_not_ge h3600)
  by_cases h3700 : 3700 ≤ j
  case neg => exact both sample_3600 h3600 (lt_of_not_ge h3700)
  by_cases h3800 : 3800 ≤ j
  case neg => exact both sample_3700 h3700 (lt_of_not_ge h3800)
  by_cases h3900 : 3900 ≤ j
  case neg => exact both sample_3800 h3800 (lt_of_not_ge h3900)
  by_cases h4000 : 4000 ≤ j
  case neg => exact both sample_3900 h3900 (lt_of_not_ge h4000)
  by_cases h4100 : 4100 ≤ j
  case neg => exact both sample_4000 h4000 (lt_of_not_ge h4100)
  by_cases h4200 : 4200 ≤ j
  case neg => exact both sample_4100 h4100 (lt_of_not_ge h4200)
  by_cases h4300 : 4300 ≤ j
  case neg => exact both sample_4200 h4200 (lt_of_not_ge h4300)
  by_cases h4400 : 4400 ≤ j
  case neg => exact both sample_4300 h4300 (lt_of_not_ge h4400)
  by_cases h4500 : 4500 ≤ j
  case neg => exact both sample_4400 h4400 (lt_of_not_ge h4500)
  by_cases h4600 : 4600 ≤ j
  case neg => exact both sample_4500 h4500 (lt_of_not_ge h4600)
  by_cases h4700 : 4700 ≤ j
  case neg => exact both sample_4600 h4600 (lt_of_not_ge h4700)
  by_cases h4800 : 4800 ≤ j
  case neg => exact both sample_4700 h4700 (lt_of_not_ge h4800)
  by_cases h4900 : 4900 ≤ j
  case neg => exact both sample_4800 h4800 (lt_of_not_ge h4900)
  by_cases h5000 : 5000 ≤ j
  case neg => exact both sample_4900 h4900 (lt_of_not_ge h5000)
  by_cases h5100 : 5100 ≤ j
  case neg => exact both sample_5000 h5000 (lt_of_not_ge h5100)
  by_cases h5200 : 5200 ≤ j
  case neg => exact both sample_5100 h5100 (lt_of_not_ge h5200)
  by_cases h5300 : 5300 ≤ j
  case neg => exact both sample_5200 h5200 (lt_of_not_ge h5300)
  by_cases h5400 : 5400 ≤ j
  case neg => exact both sample_5300 h5300 (lt_of_not_ge h5400)
  by_cases h5500 : 5500 ≤ j
  case neg => exact both sample_5400 h5400 (lt_of_not_ge h5500)
  by_cases h5600 : 5600 ≤ j
  case neg => exact both sample_5500 h5500 (lt_of_not_ge h5600)
  by_cases h5700 : 5700 ≤ j
  case neg => exact both sample_5600 h5600 (lt_of_not_ge h5700)
  by_cases h5800 : 5800 ≤ j
  case neg => exact both sample_5700 h5700 (lt_of_not_ge h5800)
  by_cases h5900 : 5900 ≤ j
  case neg => exact both sample_5800 h5800 (lt_of_not_ge h5900)
  by_cases h6000 : 6000 ≤ j
  case neg => exact both sample_5900 h5900 (lt_of_not_ge h6000)
  by_cases h6100 : 6100 ≤ j
  case neg => exact both sample_6000 h6000 (lt_of_not_ge h6100)
  by_cases h6200 : 6200 ≤ j
  case neg => exact both sample_6100 h6100 (lt_of_not_ge h6200)
  by_cases h6300 : 6300 ≤ j
  case neg => exact both sample_6200 h6200 (lt_of_not_ge h6300)
  by_cases h6400 : 6400 ≤ j
  case neg => exact both sample_6300 h6300 (lt_of_not_ge h6400)
  by_cases h6500 : 6500 ≤ j
  case neg => exact both sample_6400 h6400 (lt_of_not_ge h6500)
  by_cases h6600 : 6600 ≤ j
  case neg => exact both sample_6500 h6500 (lt_of_not_ge h6600)
  by_cases h6700 : 6700 ≤ j
  case neg => exact both sample_6600 h6600 (lt_of_not_ge h6700)
  by_cases h6800 : 6800 ≤ j
  case neg => exact both sample_6700 h6700 (lt_of_not_ge h6800)
  by_cases h6900 : 6900 ≤ j
  case neg => exact both sample_6800 h6800 (lt_of_not_ge h6900)
  by_cases h7000 : 7000 ≤ j
  case neg => exact both sample_6900 h6900 (lt_of_not_ge h7000)
  by_cases h7100 : 7100 ≤ j
  case neg => exact both sample_7000 h7000 (lt_of_not_ge h7100)
  by_cases h7200 : 7200 ≤ j
  case neg => exact both sample_7100 h7100 (lt_of_not_ge h7200)
  by_cases h7300 : 7300 ≤ j
  case neg => exact one sample_7200 h7200 (lt_of_not_ge h7300) (by decide)
  by_cases h7400 : 7400 ≤ j
  case neg => exact one sample_7300 h7300 (lt_of_not_ge h7400) (by decide)
  by_cases h7500 : 7500 ≤ j
  case neg => exact one sample_7400 h7400 (lt_of_not_ge h7500) (by decide)
  by_cases h7600 : 7600 ≤ j
  case neg => exact one sample_7500 h7500 (lt_of_not_ge h7600) (by decide)
  by_cases h7700 : 7700 ≤ j
  case neg => exact one sample_7600 h7600 (lt_of_not_ge h7700) (by decide)
  by_cases h7800 : 7800 ≤ j
  case neg => exact one sample_7700 h7700 (lt_of_not_ge h7800) (by decide)
  exact one sample_7800 h7800 (by omega) (by decide)

theorem agree {n m : ℕ} {L : Rows} (h : valid L)
    (h₁ : n/9=m/9) (h₂ : n/10=m/10) :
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

theorem checked : Cert twist 10 9 71100 1000000 plus minus up down := by
  intro n hn
  have he : ∃ t, passes t ∧ n/9=t/9 ∧ n/10=t/10 := by
    by_cases h : 9*(n/9)≤10*(n/10)
    · exact ⟨10*(n/10),(grid (j:=n/10) (by omega)).2 (by omega),by omega,by omega⟩
    exact ⟨9*(n/9),(grid (j:=n/9) (by omega)).1,by omega,by omega⟩
  obtain ⟨t,ht,h₁,h₂⟩ := he
  have h₃ : (9≤n ∧ n<10) ↔ 9≤t ∧ t<10 := by omega
  change dots n plus + terms part n up ≤ dots n minus + terms part n down ∧
    dots n plus + terms part n down ≤ dots n minus + terms part n up +
      (if 9≤n ∧ n<10 then 1000000 else 0)
  rw [(agree good.1 h₁ h₂).1,(agree good.2.1 h₁ h₂).1,(agree good.2.2.1 h₁ h₂).2,
    (agree good.2.2.2 h₁ h₂).2,if_congr h₃ rfl rfl]
  exact of_decide_eq_true ht

end MidAP
end A211384AP
#print axioms A211384AP.MidAP.good
#print axioms A211384AP.MidAP.checked
