import A211384Bit19Start
import A211384Bit19Bounds
import A211384Bit19Mask

/-!
# A pointwise estimate from the eight successive upper bounds
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

def Sweep : Prop :=
  window 15 85 414500000 ∧
  window 100 8 875500000 ∧
  window 108 43 1097100000 ∧
  window 151 141 1249200000 ∧
  window 292 2547 1624700000 ∧
  window 2839 3161 1988700000

variable {n m j k c i : ℕ}

theorem bound_one (ho : ok data shift m k c) (hc : c≤22841700000)
    (hn : m≤n) (hu : n< m+k) (hj : j<17) :
    pick (pack n data) j ≤ shift+c := by
  obtain ⟨hb,_,h₀,_⟩ := bounds
  have he := packed_bound clean_data hb (by unfold shift;omega)
    (by unfold shift;omega : shift+c<549755813888) ho
    (by omega : n-m<k) hj
  rwa [Nat.add_sub_of_le hn] at he

theorem bound_row (h : window i k c) (hc : c≤22841700000)
    (hl : 384*i≤n) (hu : n<384*(i+k)) (hj : j<17) :
    pick (pack n data) j ≤ shift+c := by
  have hh := h ⟨n/384-i,by omega⟩
  change ok data shift (384*(i+(n/384-i))) 384 c = true at hh
  exact bound_one hh hc (by omega) (by omega) hj

theorem checked_entry (h : Sweep) (n j : ℕ) (hj : j<17) (hn : n<2304000) :
    pick (pack n data) j ≤ shift + tailCost n + allows n j := by
  by_cases h₀ : n<4
  · have hs := start ⟨n,h₀⟩ ⟨j,hj⟩
    change pick (pack n data) j ≤ shift + allows n j at hs
    omega
  apply le_trans _ (Nat.le_add_right ..)
  by_cases h₁ : n<5550
  · have hp := pre ⟨(n-4)/118,by omega⟩
    change ok data shift (4+(n-4)/118*118) 118 0 = true at hp
    exact (bound_one hp (by decide) (by omega : 4+(n-4)/118*118≤n) (by omega) hj).trans
      (Nat.add_le_add_left (Nat.zero_le _) _)
  by_cases h₂ : n<5610
  · apply (bound_one first (by decide) (by omega : 5550≤n) (by omega) hj).trans
    unfold tailCost
    split_ifs <;> omega
  by_cases h₃ : n<5760
  · apply (bound_one second (by decide) (by omega : 5610≤n) (by omega) hj).trans
    unfold tailCost
    split_ifs <;> omega
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  by_cases h15 : n<38400
  · apply (bound_row ha (by decide) (by omega : 384*15≤n) (by omega) hj).trans
    unfold tailCost
    split_ifs <;> omega
  by_cases h100 : n<41472
  · apply (bound_row hb (by decide) (by omega : 384*100≤n) (by omega) hj).trans
    unfold tailCost
    split_ifs <;> omega
  by_cases h108 : n<57984
  · apply (bound_row hc (by decide) (by omega : 384*108≤n) (by omega) hj).trans
    unfold tailCost
    split_ifs <;> omega
  by_cases h151 : n<112128
  · apply (bound_row hd (by decide) (by omega : 384*151≤n) (by omega) hj).trans
    unfold tailCost
    split_ifs <;> omega
  by_cases h292 : n<1090176
  · apply (bound_row he (by decide) (by omega : 384*292≤n) (by omega) hj).trans
    unfold tailCost
    split_ifs <;> omega
  apply (bound_row hf (by decide) (by omega : 384*2839≤n) (by omega) hj).trans
  unfold tailCost
  split_ifs <;> omega

theorem ceiling (h : Sweep) (n i : ℕ) :
    value data n i ≤ (tailCost n:ℝ) + allows n (col i) := by
  by_cases hn : n<2304000
  · have h₀ : (pick (pack n data) (col i):ℝ) ≤ (shift:ℝ)+tailCost n+allows n (col i) := by
      exact_mod_cast checked_entry h n _ (col_le _) hn
    rw [from_pack clean_data bounds.2.1,bounds.1] at h₀
    linarith
  have h₀ := value_bound clean_data n i
  have h₁ : totalCap data ≤ tailCost n := by
    apply bounds.2.2.1.trans
    unfold tailCost
    split_ifs <;> omega
  exact h₀.trans ((Nat.cast_le.mpr h₁).trans (le_add_of_nonneg_right (by positivity)))

end A211384Bit19
#print axioms A211384Bit19.ceiling
