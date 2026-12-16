import A211384EdgeThreePrimes

/-!
# A sharpened Chebyshev estimate from the two bands in A211384TightCheb
-/
noncomputable section
namespace A211384SixthBand
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 3500000

private theorem floor_rule (t : ℕ) :
    let w : ℤ := (t:ℤ) - ↑(t/2) - ↑(t/3) - ↑(t/5) + ↑(t/30)
    0 ≤ w ∧ w ≤ 1 ∧ (1 ≤ t → t < 6 ∨ 7 ≤ t ∧ t < 10 → w=1) := by
  dsimp
  omega
private theorem factor (m i : ℕ) :
    let x (j : ℕ) := (↑((j*m)/i) : ℝ)*Λ i
    let y := x 30 - x 15 - x 10 - x 6 + (↑(m/i) : ℝ)*Λ i
    y ≤ Λ i ∧ (5*m < i ∨ (3*m < i ∧ 7*i≤30*m) → i ≤ 30*m → y = Λ i) ∧ 0 ≤ y := by
  let t := 30*m/i
  let w : ℤ := (t:ℤ) - ↑(t/2) - ↑(t/3) - ↑(t/5) + ↑(t/30)
  have a : t/2=15*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=2*(15*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have b : t/3=10*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=3*(10*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have c : t/5=6*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=5*(6*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have d : t/30=m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=30*(m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨h₀,h₁,h₂⟩ := floor_rule t
  have he : (w:ℝ)*Λ i = (↑(30*m/i):ℝ)*Λ i - (↑(15*m/i):ℝ)*Λ i -
      (↑(10*m/i):ℝ)*Λ i - (↑(6*m/i):ℝ)*Λ i + (↑(m/i):ℝ)*Λ i := by
    unfold w
    rw [a,b,c,d]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
    unfold t
    ring
  dsimp
  rw [← he]
  refine ⟨mul_le_of_le_one_left vonMangoldt_nonneg (by exact_mod_cast (show w ≤ 1 from h₁)),?_,
    mul_nonneg (by exact_mod_cast (show 0 ≤ w from h₀)) vonMangoldt_nonneg⟩
  intro hi hi'
  have hl : 1 ≤ t := Nat.div_pos hi' (by omega)
  have hu : t < 6 ∨ 7≤t ∧ t<10 := by
    rcases hi with hi|hi
    · exact Or.inl ((Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (by omega))
    exact Or.inr ⟨(Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr hi.2,
      (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (by omega)⟩
  rw [show w = 1 from h₂ hl hu,Int.cast_one,one_mul]

theorem sharpen (m : ℕ) :
    ψ (30*(7*m):ℕ) + ψ (30*m:ℕ) ≤
      weight (7*m) + ψ (5*(7*m):ℕ) + ψ (3*(7*m):ℕ) := by
  have h (k : ℕ) (hk : k≤30*(7*m)) :
      ψ (k:ℕ) = ∑ i ∈ Ioc 0 (30*(7*m)), if i ≤ k then Λ i else 0 := by
    rw [psi,Nat.floor_natCast,←sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    omega
  rw [h (30*m) (by omega),h (5*(7*m)) (by omega),h (3*(7*m)) (by omega),
    psi,Nat.floor_natCast,weight,fac_sum _ _ (le_refl (30*(7*m))),
    fac_sum _ (30*(7*m)) (by omega),fac_sum _ (30*(7*m)) (by omega),
    fac_sum _ (30*(7*m)) (by omega),fac_sum _ (30*(7*m)) (by omega),
    ←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib,
    ←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := factor (7*m) i
  have h₄ := (mem_Ioc.mp hi).2
  split_ifs <;> first | omega | linarith only [h₃] | linarith only [h₂ (by omega) h₄]

theorem rates : 2763/100 ≤ rate ∧ rate ≤ 2764/100 := by
  unfold rate
  rw [show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

end A211384SixthBand
#print axioms A211384SixthBand.rates
#print axioms A211384SixthBand.sharpen
