import A211384AP19Tail

/-!
# Counting the primes strictly between m and 6m/5
-/
noncomputable section
namespace A211384AP19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log

set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {z m : ℕ}

def selected (m z : ℕ) := (Ioc m (z/5)).filter fun i => i.Prime ∧ i%24=17

theorem price (hm : 4≤ m) (hz : m≤z) :
    prize z ≤ 100000000*(ψ (z:ℝ) - θ (z:ℝ) + (m-z/6:ℕ)*log z + (selected m z).card*log z) := by
  let S := selected m z
  have hs : S ⊆ Ioc 0 z := (filter_subset ..).trans (Ioc_subset_Ioc (Nat.zero_le _) (Nat.div_le_self ..))
  have ht : Ioc (z/6) m ⊆ Ioc 0 z := Ioc_subset_Ioc (Nat.zero_le _) hz
  have hlog := log_natCast_nonneg z
  calc
    prize z ≤ 100000000*∑ i ∈ Ioc 0 z, ((if ¬i.Prime then Λ i else 0) +
        (if i ∈ Ioc (z/6) m then log z else 0) + (if i ∈ S then log z else 0)) := by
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
        have h₄ : z/6< i ∧ i≤z/5 := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0<6), Nat.le_div_iff_mul_le (by decide : 0<5)]
          have h₄ := (Nat.div_lt_iff_lt_mul hi₀).mp (show z/i<6 by omega)
          have h₅ := (Nat.le_div_iff_mul_le hi₀).mp (show 5≤z/i by omega)
          omega
        push_cast
        by_cases hp : i.Prime
        · rw [if_neg (not_not.mpr hp)]
          by_cases h : i ≤ m
          · rw [if_pos (mem_Ioc.mpr ⟨h₄.1,h⟩)]
            split <;> linarith
          have hr : i%24=17 := by
            have hl : 3 < i := by omega
            have hx := hp.eq_two_or_odd
            have hy : ¬3∣i := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
            have hB : ∀ n : Fin 24, n.val%2=1 → n.val%3≠0 →
                col n.val=5 ∨ col n.val=8 → n.val=17 := by decide
            apply hB ⟨i%24,by omega⟩ (by change i%24%2=1;omega) (by change i%24%3≠0;omega)
            simpa only [col_mod] using h₃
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

theorem many (hw : 13000*(z:ℝ)≤prize z) (hz₀ : 10^39≤z) (hm : 4≤ m) (hz : m≤z)
    (hr : m-z/6 ≤ 10^29) : 100001 < (selected m z).card := by
  by_contra! hc
  have h₀ : (10:ℝ)^39≤z := by exact_mod_cast hz₀
  have h₁ : 0<(z:ℝ) := by linarith
  have h₂ := log_le_sub_one_of_pos (show 0<(z:ℝ)/2^126 by positivity)
  rw [log_div h₁.ne' (by positivity),log_pow] at h₂
  norm_num at h₂
  have hlog : log z ≤ (z:ℝ)/10^35 := by linarith [log_two_lt_d9]
  have h₃ := psi_sub_theta_le (show 1 ≤ (z:ℝ) by linarith)
  have h₄ := (A211384SixthBand.light (x:=z) (y:=z) (by linarith) le_rfl).2
  have h₅ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : ((m-z/6:ℕ):ℝ)≤10^29) (log_natCast_nonneg z)
  have h₆ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc : ((selected m z).card:ℝ) ≤ 100001) (log_natCast_nonneg z)
  linarith only [hw,h₀,hlog,h₃,h₄,h₅,h₆,price hm hz]

theorem supply (h : window 0 13000) (hm : 2^127 ≤ m) {k : ℕ} (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ f i%24=17 := by
  let c := 30*common
  let z := c*(6*m/c)
  have hz₀ : 10^39 ≤ z ∧ m≤z ∧ m-z/6≤10^29 ∧ z≤6*m := by
    unfold z c common
    norm_num at hm ⊢
    omega
  let S := selected m z
  have h₀ : 100001<S.card := many (mass h rfl hz₀.1) hz₀.1 (by norm_num at hm;omega)
    hz₀.2.1 hz₀.2.2.1
  have h₁ : k≤(S.erase (z/5)).card := by rw [card_erase_eq_ite];split <;> omega
  refine ⟨(S.erase (z/5)).orderEmbOfCardLe h₁,fun i => ?_⟩
  let y := (S.erase (z/5)).orderEmbOfCardLe h₁ i
  change y.Prime ∧ m<y ∧ 5*y<6*m ∧ y%24=17
  obtain ⟨he,hy⟩ := mem_erase.mp ((S.erase (z/5)).orderEmbOfCardLe_mem h₁ i)
  obtain ⟨⟨hl,hu⟩,hp,hr⟩ := (mem_filter.mp hy).imp_left mem_Ioc.mp
  change y≠z/5 at he
  change y≤z/5 at hu
  exact ⟨hp,hl,by omega,hr⟩

end A211384AP19
#print axioms A211384AP19.price
#print axioms A211384AP19.many
#print axioms A211384AP19.supply
