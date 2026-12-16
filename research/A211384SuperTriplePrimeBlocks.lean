import A211384SuperTripleMany

/-!
# Prime choices in the two intervals of the row argument

Use the prime number theorem on a finite family of disjoint
proportional intervals. Both collections may be arbitrarily large.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
open Finset
open scoped Topology

variable {K i j D : ℕ}

private def slice (n : ℕ) :=
  (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ 11 [MOD 12])

private noncomputable def mass (n : ℕ) := ∑ p ∈ slice n, Real.log p

theorem prime_cell (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ p, p.Prime ∧ D*n<p ∧ p≤(D+1)*n := by
  have hu : Tendsto (fun n : ℕ => mass n / n) atTop (𝓝 (1/4:ℝ)) := by
    have hφ : Nat.totient 12 = 4 := by decide
    simpa [mass,slice,hφ,one_div,Function.comp_def] using
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (by decide : Nat.Coprime 11 12)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht (i : ℕ) (hi : 0 < i) : Tendsto (fun n : ℕ => i*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hi) tendsto_id
  have hx := (hu.comp (ht (D+1) (by omega))).const_mul ((D:ℝ)+1)
  have hy := (hu.comp (ht D hD)).const_mul (D:ℝ)
  filter_upwards [hy.eventually_lt hx (by linarith),eventually_gt_atTop 0] with n h hn
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  have hg : mass (D*n) < mass ((D+1)*n) := by
    have hn' : 0<(n:ℝ) := by positivity
    have hd' : 0<(D:ℝ) := by positivity
    field_simp at h
    linarith
  by_contra! h'
  have he : slice (D*n)=slice ((D+1)*n) := by
    ext p
    simp only [slice,mem_filter,mem_Ioc]
    constructor
    · exact fun ⟨⟨h₀,h₁⟩,h₂⟩ => ⟨⟨h₀,h₁.trans (Nat.mul_le_mul_right _ (by omega))⟩,h₂⟩
    rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩
    exact ⟨⟨h₀,le_of_not_gt fun h₄ => (h' p h₂ h₄).not_ge h₁⟩,h₂,h₃⟩
  unfold mass at hg
  rw [he] at hg
  exact hg.false

theorem prime_block (hD : 0<D) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ D*n < f i ∧ f i ≤ (D+K)*n := by
  have hf : ∀ᶠ n : ℕ in atTop, ∀ i : Fin K,
      ∃ p, p.Prime ∧ (D+i.val)*n<p ∧ p≤(D+i.val+1)*n :=
    eventually_all.mpr fun i => prime_cell (by omega)
  filter_upwards [hf] with n h
  choose f hp hl hu using h
  have hs : StrictMono f := by
    intro i j hij
    exact (hu i).trans_lt ((Nat.mul_le_mul_right n (show D+i.val+1≤D+j.val by omega)).trans_lt (hl j))
  exact ⟨⟨f,hs.injective⟩,fun i => ⟨hp i,
    (Nat.mul_le_mul_right n (by omega : D≤D+i.val)).trans_lt (hl i),
    (hu i).trans (Nat.mul_le_mul_right n (by omega))⟩⟩

theorem row_prime_block (hK : 0<K) :
    ∀ᶠ p : ℕ in atTop, ∃ f g : Fin K ↪ ℕ,
      (∀ i, (f i).Prime ∧ 3 < f i) ∧ (∀ j, (g j).Prime ∧ 3 < g j) ∧
      ∀ i j, Rows p (f i) (g j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((prime_block (by omega : 0 < 14*K) K).and (prime_block (by omega : 0 < 66*K) K))
  filter_upwards [eventually_ge_atTop (40*K*(N+20))] with p hp
  let n := p/(40*K)
  have hm : N+20 ≤ n := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := hN n (by omega)
  have h₁ : 40*K*n ≤ p := Nat.mul_div_le ..
  have h₂ : p < 40*K*(n+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₃ : 20*K ≤ K*n := by rw [mul_comm];exact Nat.mul_le_mul_left K (by omega)
  rw [mul_add,mul_one,mul_assoc] at h₂
  rw [mul_assoc] at h₁
  have hx (i : Fin K) : (f i).Prime ∧ 14*(K*n)<f i ∧ f i ≤ 15*(K*n) := by
    have h := hf i
    rw [show 14*K+K=15*K by omega,mul_assoc,mul_assoc] at h
    exact h
  have hy (i : Fin K) : (g i).Prime ∧ 66*(K*n)<g i ∧ g i ≤ 67*(K*n) := by
    have h := hg i
    rw [show 66*K+K=67*K by omega,mul_assoc,mul_assoc] at h
    exact h
  exact ⟨f,g,fun i => ⟨(hx i).1,by have := (hx i).2.1;omega⟩,
    fun i => ⟨(hy i).1,by have := (hy i).2.1;omega⟩,fun i j => by
      have := (hx i).2
      have := (hy j).2
      unfold Rows
      omega⟩

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.prime_cell
#print axioms SuperGrowth.Triple.prime_block
#print axioms SuperGrowth.Triple.row_prime_block
