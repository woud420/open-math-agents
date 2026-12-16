import A211384Low18Rotate

/-!
# A short interval containing many primes in any odd class modulo sixteen
-/
noncomputable section
namespace A211384Low18.Rotate
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 hiding tailCost allows passes window bounds clean_data common data prize mass tail_upper ceiling
open A211384Six18 hiding selected prize mass many supply price
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {z m k c : ℕ}
def prize (c z : ℕ) := ∑ i ∈ Ioc 0 z, (allows (z/i) (col (c*i)):ℝ)*Λ i

theorem mass (c : ℕ) (h : window 0 15000) (hz : z=30*common*k) (hx : 2*10^39≤z) :
    2000*(z:ℝ) ≤ prize c z := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := bounds
  have h₅ := cost_lower c clean_data (by decide : 0<common) ((by decide : 10^37≤2*10^39).trans hx)
    hz h₁ h₂ h₃ h₄
  have hu : cost c common k z data ≤ takeSum z tailCost + prize c z := by
    rw [cost_formula c clean_data hz h₁ h₂,takeSum,prize,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (A211384Six18.ceiling h _ (c*i)) vonMangoldt_nonneg
  push_cast at h₅
  linarith only [h₅,hu,tail_upper hx,Nat.cast_nonneg (α:=ℝ) z]

def selected (c m z : ℕ) := (Ioc m (z/15)).filter fun i => i.Prime ∧ (c*i)%16=11

theorem price (hc : c%2=1) (hm : 2≤ m) (hz : m≤z) :
    prize c z ≤ 100000000*(ψ (z:ℝ) - θ (z:ℝ) + (m-z/18:ℕ)*log z + (selected c m z).card*log z) := by
  let S := selected c m z
  have hs : S ⊆ Ioc 0 z := (filter_subset ..).trans (Ioc_subset_Ioc (Nat.zero_le _) (Nat.div_le_self ..))
  have ht : Ioc (z/18) m ⊆ Ioc 0 z := Ioc_subset_Ioc (Nat.zero_le _) hz
  have hlog := log_natCast_nonneg z
  calc
    prize c z ≤ 100000000*∑ i ∈ Ioc 0 z, ((if ¬i.Prime then Λ i else 0) +
        (if i ∈ Ioc (z/18) m then log z else 0) + (if i ∈ S then log z else 0)) := by
      rw [prize,mul_sum]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
      have h₀ := vonMangoldt_nonneg (n:=i)
      have h₁ : Λ i ≤ log z := vonMangoldt_le_log.trans
        (log_le_log (by exact_mod_cast hi₀) (by exact_mod_cast hi₁))
      unfold allows
      split
      · rename_i hh
        obtain ⟨h₂,h₂₁,h₃⟩ := hh
        have h₄ : z/18< i ∧ i≤z/15 := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0<18), Nat.le_div_iff_mul_le (by decide : 0<15)]
          have h₄ := (Nat.div_lt_iff_lt_mul hi₀).mp (show z/i<18 by omega)
          have h₅ := (Nat.le_div_iff_mul_le hi₀).mp (show 15≤z/i by omega)
          omega
        push_cast
        by_cases hp : i.Prime
        · rw [if_neg (not_not.mpr hp)]
          by_cases h : i ≤ m
          · rw [if_pos (mem_Ioc.mpr ⟨h₄.1,h⟩)]
            split <;> linarith
          have hr : (c*i)%16=11 := by
            have := hp.eq_two_or_odd
            have hh : (c*i)%2=1 := by rw [Nat.mul_mod,hc];omega
            unfold col at h₃
            split at h₃ <;> omega
          have hs' : i ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h₄.2⟩,hp,hr⟩
          rw [if_pos hs']
          split <;> linarith
        rw [if_pos hp]
        split_ifs <;> linarith
      rw [Nat.cast_zero,zero_mul]
      split_ifs <;> positivity
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←sum_filter,
        psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,filter_mem_eq_inter,
        inter_eq_right.mpr ht,filter_mem_eq_inter,inter_eq_right.mpr hs,
        sum_const,sum_const,Nat.card_Ioc,nsmul_eq_mul,nsmul_eq_mul]

theorem many (hc₀ : c%2=1) (hw : 2000*(z:ℝ)≤prize c z) (hz₀ : 2*10^39≤z) (hm : 2≤ m) (hz : m≤z)
    (hr : m-z/18 ≤ 10^29) : 100001 < (selected c m z).card := by
  by_contra! hc
  have h₀ : 2*(10:ℝ)^39≤z := by exact_mod_cast hz₀
  have h₁ : 0<(z:ℝ) := by linarith
  have h₂ := log_le_sub_one_of_pos (show 0<(z:ℝ)/2^126 by positivity)
  rw [log_div h₁.ne' (by positivity),log_pow] at h₂
  norm_num at h₂
  have hlog : log z ≤ (z:ℝ)/10^35 := by linarith [log_two_lt_d9]
  have h₃ := psi_sub_theta_le (show 1 ≤ (z:ℝ) by linarith)
  have h₄ := (A211384SixthBand.light (x:=z) (y:=z) (by linarith) le_rfl).2
  have h₅ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : ((m-z/18:ℕ):ℝ)≤10^29) (log_natCast_nonneg z)
  have h₆ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc : ((selected c m z).card:ℝ) ≤ 100001) (log_natCast_nonneg z)
  linarith only [hw,h₀,hlog,h₃,h₄,h₅,h₆,price hc₀ hm hz]

theorem supply (hc : c%2=1) (h : window 0 15000) (hm : 2^127 ≤ m) {k : ℕ} (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ (c*f i)%16=11 := by
  let D := 30*common
  let z := D*(18*m/D)
  have hz₀ : 2*10^39 ≤ z ∧ m≤z ∧ m-z/18≤10^29 ∧ z≤18*m := by
    unfold z D common
    norm_num at hm ⊢
    omega
  let S := selected c m z
  have h₀ : 100001<S.card := many hc (mass c h rfl hz₀.1) hz₀.1 (by norm_num at hm;omega)
    hz₀.2.1 hz₀.2.2.1
  have h₁ : k≤(S.erase (z/15)).card := by rw [card_erase_eq_ite];split <;> omega
  refine ⟨(S.erase (z/15)).orderEmbOfCardLe h₁,fun i => ?_⟩
  let y := (S.erase (z/15)).orderEmbOfCardLe h₁ i
  change y.Prime ∧ m<y ∧ 5*y<6*m ∧ (c*y)%16=11
  obtain ⟨he,hy⟩ := mem_erase.mp ((S.erase (z/15)).orderEmbOfCardLe_mem h₁ i)
  obtain ⟨⟨hl,hu⟩,hp,hr⟩ := (mem_filter.mp hy).imp_left mem_Ioc.mp
  change y≠z/15 at he
  change y≤z/15 at hu
  exact ⟨hp,hl,by omega,hr⟩


theorem seven (h : window 0 15000) (hm : 2^127 ≤ m) (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ f i%16=7 := by
  obtain ⟨f,hf⟩ := supply (c:=13) (by decide) h hm hk
  exact ⟨f,fun i => by obtain ⟨hp,hl,hu,hr⟩ := hf i;exact ⟨hp,hl,hu,by omega⟩⟩

end A211384Low18.Rotate
#print axioms A211384Low18.Rotate.supply
#print axioms A211384Low18.Rotate.seven
