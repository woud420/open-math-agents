import A211384Weights

/-!
# Harmonic second moments for the two long factors

For divisors d,e of n, send (n,d,e) to
(g,d/g,e/g,n/lcm(d,e)) with g=gcd(d,e). The product recovers n,
and the first three entries recover d,e. Dropping the coprimality
and product constraints gives the fourth power of a harmonic sum.
-/

noncomputable section
namespace A211384Vaughan
open Finset ArithmeticFunction

private abbrev Triple := (_n : ℕ) × (ℕ × ℕ)
private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def encode (x : Triple) : Quad :=
  let d := x.2.1
  let e := x.2.2
  let g := d.gcd e
  (g,d/g,e/g,x.1/(d.lcm e))

private def product (x : Quad) := x.1*x.2.1*x.2.2.1*x.2.2.2

private def decode (x : Quad) : Triple := ⟨product x,x.1*x.2.1,x.1*x.2.2.1⟩

private def triples (N : ℕ) : Finset Triple :=
  (Ioc 0 N).sigma (fun n => n.divisors ×ˢ n.divisors)

private def quads (N : ℕ) : Finset Quad :=
  Ioc 0 N ×ˢ Ioc 0 N ×ˢ Ioc 0 N ×ˢ Ioc 0 N

private theorem factors {d e : ℕ} (hd : 0 < d) :
    d.gcd e * (d/d.gcd e) * (e/d.gcd e) = d.lcm e := by
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left e hd)
  rw [Nat.gcd_mul_lcm, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

private theorem recover {N : ℕ} {x : Triple} (hx : x ∈ triples N) :
    decode (encode x) = x := by
  obtain ⟨n,d,e⟩ := x
  obtain ⟨hn,hde⟩ := mem_sigma.mp hx
  obtain ⟨hd,he⟩ := mem_product.mp hde
  have hdp := Nat.pos_of_mem_divisors hd
  have hl := Nat.lcm_dvd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1
  simp only [encode,decode,product]
  rw [factors hdp, Nat.mul_div_cancel' hl, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

private theorem prod_encode {N : ℕ} {x : Triple} (hx : x ∈ triples N) :
    product (encode x) = x.1 :=
  congrArg Sigma.fst (recover hx)

private theorem inside {N : ℕ} {x : Quad} (h : product x ∈ Ioc 0 N) : x ∈ quads N := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨hp,hN⟩ := mem_Ioc.mp h
  change 0 < a*b*c*d at hp
  have habc := Nat.pos_of_mul_pos_right hp
  have hab := Nat.pos_of_mul_pos_right habc
  simp only [quads,mem_product,mem_Ioc]
  refine ⟨⟨Nat.pos_of_mul_pos_right hab, ?_⟩, ⟨Nat.pos_of_mul_pos_left hab,?_⟩,
    ⟨Nat.pos_of_mul_pos_left habc,?_⟩, ⟨Nat.pos_of_mul_pos_left hp,?_⟩⟩
  all_goals
    apply le_trans _ hN
    apply Nat.le_of_dvd hp
    simp [dvd_mul_of_dvd_left]

private theorem sum_quads (N : ℕ) :
    (∑ x ∈ quads N, (product x:ℝ)⁻¹) = (∑ n ∈ Ioc 0 N, (n:ℝ)⁻¹)^4 := by
  simp only [quads, sum_product, product, Nat.cast_mul, mul_inv]
  simp only [← mul_sum, ← sum_mul]
  ring

private theorem sum_triples (N : ℕ) :
    (∑ x ∈ triples N, (x.1:ℝ)⁻¹) =
      ∑ n ∈ Ioc 0 N, (#n.divisors:ℝ)^2 / n := by
  rw [triples,sum_sigma]
  apply sum_congr rfl
  intro n _
  simp [nsmul_eq_mul,sq,div_eq_mul_inv]

theorem divisor_moment {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, (#n.divisors:ℝ)^2 / n ≤ (1 + Real.log N)^4 := by
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (harmonic_bound hN) 4)
  rw [← sum_quads, ← sum_triples]
  apply sum_le_sum_of_injOn encode
  · exact fun x hx y hy he => (recover hx).symm.trans ((congrArg decode he).trans (recover hy))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply inside
    rw [prod_encode hx]
    exact (mem_sigma.mp hx).1
  · intro x hx
    rw [prod_encode hx]
  · intros
    positivity

theorem longMu_moment (U : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, |longMu U n|^2 / n ≤ (1 + Real.log N)^4 := by
  apply le_trans _ (divisor_moment hN)
  apply sum_le_sum
  intro n _
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (longMu_bound U n) 2) (Nat.cast_nonneg n)

theorem high_moment (U : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, |high U Λ n|^2 / n ≤ (1 + Real.log N)^4 := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hbase : 1 ≤ 1 + Real.log N := by linarith
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (1+Real.log N)^2 * (n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (abs_nonneg _)
      by_cases hu : n ≤ U
      · rw [high_zero _ hu,abs_zero]
        positivity
      change |Λ n - low U Λ n| ≤ _
      rw [low_zero _ (by omega),sub_zero,abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans ((Real.log_le_log (by positivity)
        (Nat.cast_le.mpr hn')).trans (by linarith))
    _ ≤ (1+Real.log N)^2 * (1+Real.log N) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_bound hN) (by positivity)
    _ = (1+Real.log N)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hbase (by decide)

end A211384Vaughan
