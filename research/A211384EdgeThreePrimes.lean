import A211384EdgeBertrand

/-!
# Many primes between m and 4m/3

The Chebyshev estimate has enough room for at least 201 primes.
-/

noncomputable section
namespace A211384EdgeBertrand
open Finset Real Chebyshev A211384Cheb
set_option maxHeartbeats 2200000

theorem wide {k : ℕ} (hk : 25000≤k) : θ (90*(k+1):ℕ) + 200*log (120*k:ℕ) < θ (120*k:ℕ) := by
  have hk' : (25000:ℝ) ≤ ↑k := by exact_mod_cast hk
  have h₁ := (weight_error (show 0 < 4*k by omega)).1.trans (cheb (4*k)).1
  have h₂ := (cheb (3*(k+1))).2.trans
    (add_le_add_left (weight_error (show 0 < 3*(k+1) by omega)).2 _)
  have h₃ := psi_le (show (1:ℝ) ≤ ↑(5*(3*(k+1))) by exact_mod_cast (by omega : 1 ≤ 5*(3*(k+1))))
  have h₄ := psi_sub_theta_le (show (1:ℝ) ≤ ↑(30*(4*k)) by exact_mod_cast (by omega : 1 ≤ 30*(4*k)))
  have h₅ := theta_le_psi (↑(30*(3*(k+1)):ℕ))
  have he := minor hk' (x:=120*k) (c:=11) (by linarith) (by linarith) (by norm_num) (by linarith)
  have hf := minor hk' (x:=90*(k+1)) (c:=10) (by linarith) (by linarith) (by norm_num) (by linarith)
  have hg := minor hk' (x:=15*(k+1)) (c:=4) (by linarith) (by linarith) (by norm_num) (by linarith)
  norm_num [← mul_assoc] at h₁ h₂ h₃ h₄ h₅ he hf hg ⊢
  linarith [mul_le_mul_of_nonneg_right rate_bound (show (0:ℝ) ≤ k-3 by linarith),
    mul_le_mul_of_nonneg_right log_four (show (0:ℝ) ≤ 15*(k+1) by positivity)]

theorem card_between {a b : ℕ} {k : ℕ} (h : θ (a:ℝ)+k*log b<θ (b:ℝ)) :
    k<#((Ioc a b).filter Nat.Prime) := by
  have ha : a<b := by
    by_contra! hu
    have hb := theta_mono (show (b:ℝ)≤a by exact_mod_cast hu)
    have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (log_natCast_nonneg b)
    linarith
  have he : θ (a:ℝ)+(∑ i ∈ Ioc a b with i.Prime, log i)=θ (b:ℝ) := by
    rw [theta,theta,Nat.floor_natCast,Nat.floor_natCast,sum_filter,sum_filter,sum_filter]
    rw [←sum_union (Ioc_disjoint_Ioc_of_le le_rfl),Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) ha.le]
  have hf : (∑ i ∈ Ioc a b with i.Prime, log i) ≤
      (#((Ioc a b).filter Nat.Prime):ℝ)*log b := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    have hh := mem_Ioc.mp (mem_filter.mp hi).1
    exact log_le_log (by exact_mod_cast (by omega : 0< i)) (by exact_mod_cast hh.2)
  by_contra! hn
  have hg := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hn) (log_natCast_nonneg b)
  linarith

theorem many {m k : ℕ} (hm : 2250000 ≤ m) (hk : k≤201) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<4*m := by
  let r := m/90
  let P := (Ioc (90*(r+1)) (120*r)).filter Nat.Prime
  have h : k≤P.card := hk.trans (card_between (k:=200) (by
    simpa only [Nat.cast_ofNat] using wide (show 25000≤r by unfold r; omega)))
  refine ⟨P.orderEmbOfCardLe h,?_⟩
  intro i
  let y := P.orderEmbOfCardLe h i
  change y.Prime ∧ m<y ∧ 3*y<4*m
  obtain ⟨⟨hl,hu⟩,hp⟩ := mem_filter.mp (P.orderEmbOfCardLe_mem h i) |>.imp_left mem_Ioc.mp
  change 90*(r+1)<y at hl
  change y≤120*r at hu
  change y.Prime at hp
  have he : y≠120*r := by
    intro he
    rcases (Nat.dvd_prime hp).mp (show 2∣y by omega) with h|h <;> omega
  unfold r at hl hu he
  exact ⟨hp,by omega,by omega⟩

theorem three {m : ℕ} (hm : 2250000 ≤ m) :
    ∃ s t u : ℕ, s.Prime ∧ t.Prime ∧ u.Prime ∧ m<s ∧ s<t ∧ t<u ∧ 3*u<4*m := by
  obtain ⟨f,h⟩ := many hm (by decide : 3≤201)
  exact ⟨f 0,f 1,f 2,(h 0).1,(h 1).1,(h 2).1,(h 0).2.1,f.strictMono (by decide),
    f.strictMono (by decide),(h 2).2.2⟩

#print axioms three
end A211384EdgeBertrand
