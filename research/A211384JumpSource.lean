import A211384GreedyRisePrevious

/-!
# New factors surviving cancellation against a given term
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

/-- Rounding contributes exactly this much after cancelling against x. -/
def source (x i : ℕ) := missing (a i) x / missing (M i) x

theorem modulus_all {i : ℕ} (hi : 0< i) : M i ∣ a i := by
  by_cases h : 3≤ i
  · exact modulus_dvd h
  interval_cases i <;> decide

theorem reduce_mono {b c : ℕ} (x : ℕ) (hb : 0<b) (hc : 0<c) (h : b∣c) :
    missing b x ∣ missing c x := by
  apply (lift_iff hb).mp
  exact h.trans ((lift_iff hc).mpr (dvd_refl _))

theorem source_eq {i : ℕ} (x : ℕ) (hi : 0< i) :
    missing (M i) x * source x i = missing (a i) x :=
  Nat.mul_div_cancel' (reduce_mono x (Nat.pos_of_dvd_of_pos (modulus_all hi) (pos _ hi))
    (pos _ hi) (modulus_all hi))

theorem source_pos {i : ℕ} (x : ℕ) (hi : 0< i) : 0<source x i :=
  Nat.pos_of_mul_pos_left (by rw [source_eq x hi];exact missing_pos _ (pos _ hi) :
    0<missing (M i) x * source x i)

theorem source_dvd {i : ℕ} (x : ℕ) (hi : 0< i) : source x i ∣ a i / M i := by
  have h := Nat.pos_of_dvd_of_pos (modulus_all hi) (pos _ hi)
  apply Nat.dvd_of_mul_dvd_mul_left (missing_pos x h)
  rw [source_eq _ hi, ←lift_iff (pos _ hi), ←mul_assoc]
  have hd : M i ∣ x*missing (M i) x := (lift_iff h).mpr (dvd_refl _)
  have ht := Nat.mul_dvd_mul hd (dvd_refl (a i / M i))
  rwa [Nat.mul_div_cancel' (modulus_all hi)] at ht

theorem source_one {x i : ℕ} (hi : 0< i) (h : a i ∣ x) : source x i=1 := by
  apply Nat.dvd_one.mp
  apply dvd_trans (b:=missing (a i) x)
  · rw [←source_eq _ hi]
    exact dvd_mul_left ..
  exact (lift_iff (pos _ hi)).mp (by simpa using h)

theorem source_reset {x i : ℕ} (hi : 0< i) (h : a i=M i) : source x i=1 := by
  have ht := source_dvd x hi
  rw [←h, Nat.div_self (pos _ hi)] at ht
  exact Nat.dvd_one.mp ht

theorem inherit {i : ℕ} (x : ℕ) (hi : 0< i) :
    missing (M i) x ∣ ∏ j ∈ i.properDivisors, source x j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply (lift_iff (Nat.pos_of_dvd_of_pos (modulus_all hi) (pos _ hi))).mp
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hj
    have hj₀ := Nat.pos_of_dvd_of_pos hd hi
    apply (lift_iff (pos _ hj₀)).mpr
    rw [←source_eq _ hj₀,←Finset.prod_erase_mul i.properDivisors _ hj]
    refine Nat.mul_dvd_mul ((ih j hl hj₀).trans ?_) (dvd_refl _)
    apply Finset.prod_dvd_prod_of_subset
    intro k hk
    obtain ⟨he,hk⟩ := Nat.mem_properDivisors.mp hk
    exact Finset.mem_erase.mpr ⟨hk.ne,Nat.mem_properDivisors.mpr ⟨he.trans hd,hk.trans hl⟩⟩

/-- Each source divides the residual modulus, and together they cover it. -/
theorem sandwich {i : ℕ} (x : ℕ) (hi : 0< i) :
    i.properDivisors.lcm (source x) ∣ missing (M i) x ∧
    missing (M i) x ∣ ∏ j ∈ i.properDivisors, source x j := by
  refine ⟨Finset.lcm_dvd ?_, inherit x hi⟩
  intro j hj
  have hj₀ := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hj).1 hi
  have ht := reduce_mono x (pos _ hj₀)
    (Nat.pos_of_dvd_of_pos (modulus_all hi) (pos _ hi)) (Finset.dvd_lcm (f:=a) hj)
  rw [←source_eq x hj₀] at ht
  exact (dvd_mul_left ..).trans ht

#print axioms source_dvd
#print axioms sandwich
end A211384Jump
