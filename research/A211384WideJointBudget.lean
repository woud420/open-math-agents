import A211384WideJointOrigin

/-!
# A lower bound on rounding contributions with a unique multiple

For every d in the budget there is exactly one multiple in [b,M).
It is at that multiple that a selected prime can enter the product.
Only the simple prime factors of the rounding multiplier at d missing
the earlier divisors of the multiple count towards this upper bound.
-/

namespace A211384Wide
open A211384ABC A211384Research Finset Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2000000

def roundingBudget (b M : ℕ) :=
  ∏ n∈Ico b M, ∏ d∈origins b M n, mass (round d) (before n d) 1

variable {A W b M n : ℕ}

theorem rounding_budget_dvd (hb : 0<b) (hM : b+4≤M) :
    mass (∏ i∈Ico b M,a i) 1 1 ∣ roundingBudget b M := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨n,hn,d,hd,_,_,_,h,_⟩ := interval_origin hb hM hr
  exact h.trans ((dvd_prod_of_mem (fun d => mass (round d) (before n d) 1) hd).trans
    (dvd_prod_of_mem (fun n => ∏ d∈origins b M n, mass (round d) (before n d) 1) hn))

theorem rounding_budget_pos (b M : ℕ) : 0<roundingBudget b M :=
  prod_pos fun _ _ => prod_pos fun _ _ => mass_pos ..

theorem rounding_budget {η : ℝ} (hη : 0<η) (hη' : η<1/2)
    (hb : 0<b) (hM : b+4≤M) (ht : (heightThreshold η:ℝ) ≤ L (a M)-L W)
    (hw : a M≤a b+W) :
    ((M-b:ℕ):ℝ)*((1-2*η)*L (a M)-2*L (radical (a M))-(((M-b:ℕ):ℝ)+1)*L W) ≤
      L (roundingBudget b M) := by
  have h (i : ℕ) (hi : i∈Ico b M) : 0< i ∧ i<M ∧ a M≤a i+W :=
    ⟨hb.trans_le (mem_Ico.mp hi).1,(mem_Ico.mp hi).2,
      hw.trans (Nat.add_le_add_right (increasing.monotone (mem_Ico.mp hi).1) _)⟩
  have h₀ := interval_mass hη hη' ht h
  rw [Nat.card_Ico] at h₀
  exact h₀.trans (lmono (mass_pos ..) (Nat.le_of_dvd
    (rounding_budget_pos ..) (rounding_budget_dvd hb hM)))

theorem square_budget :
    ∀ᶠ p : ℕ in atTop, ∀ e D : ℕ, 1≤D → 4*(D*p+D+2)≤e →
      a (p^2)=a p^e → window p ≤ a p^D →
        a (p^2)^p < roundingBudget (p*(p-1)) (p^2)^2 := by
  filter_upwards [eventually_ge_atTop 5,A211384Wide.L_atTop.eventually
    (eventually_ge_atTop (heightThreshold (1/1000):ℝ))]
    with p hp ht e D hd he ha hw
  let b := p*(p-1)
  have hb : 0<b := Nat.mul_pos (by omega) (by omega)
  have h₀ : b+p=p^2 := by unfold b;rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),sq]
  have h₁ : 1<a p := lt_of_lt_of_le (by omega : 1<p) (increasing.id_le _)
  have h₂ := lpos h₁
  have h₃ : 4*(((D:ℝ)*p+D+2))≤e := by exact_mod_cast he
  have h₄ : (D:ℝ)≤(D:ℝ)*p := by exact_mod_cast Nat.le_mul_of_pos_right D (by omega : 0<p)
  have h₅ : (1:ℝ)≤D := by exact_mod_cast hd
  have h₆ : ((e:ℝ)-D)*L (a p) ≥ L (a p) := le_mul_of_one_le_left h₂.le (by linarith)
  change (heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have h₇ : (heightThreshold (1/1000):ℝ) ≤ L (a (p^2))-L (a p^D) := by
    rw [ha,lpow,lpow]
    rw [sub_mul] at h₆
    exact ht.trans h₆
  have h₈ : a (p^2)≤a b+a p^D := by
    change a (p^2)-a b≤a p^D at hw
    omega
  have h₉ := rounding_budget (by norm_num : (0:ℝ)<1/1000) (by norm_num) hb
    (by omega : b+4≤p^2) h₇ h₈
  rw [show p^2-b=p by omega,ha,rad_pow _ (by omega),lpow,lpow] at h₉
  have h₁₀ := rad_le (show 0<a p by omega)
  have h₁₁ : e*L (a p) <
      2*((1-2*(1/1000:ℝ))*(e*L (a p))-2*L (radical (a p))-(p+1:ℝ)*(D*L (a p))) := by
    have hE : 0<(e:ℝ) := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₃ h₂.le,mul_pos hE h₂,h₂,h₁₀]
  have h₁₂ := mul_lt_mul_of_pos_left h₁₁ (by positivity : 0<(p:ℝ))
  rw [ha]
  by_contra! h
  have h₁₃ := lmono (pow_pos (rounding_budget_pos ..) _) h
  rw [lpow,lpow,lpow] at h₁₃
  norm_num at h₁₃
  linarith only [h₉,h₁₂,h₁₃]

#print axioms square_budget
end A211384Wide
