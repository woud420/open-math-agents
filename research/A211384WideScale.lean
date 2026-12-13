import A211384WideRecurrence

/-!
# A prime sieve to a fixed power of the length

Cutoffs are 2,4,16,256,... . Require 28 additional bits of relative
accuracy before inserting each block. The logarithms of the cutoffs
double, keeping the absolute error a fixed power of the final cutoff.
-/

noncomputable section
namespace A211384Wide.Sieve
open Finset
set_option maxHeartbeats 2500000

def cut : ℕ → ℕ
  | 0 => 2
  | n+1 => (cut n)^2

def primes (y : ℕ) := (Ioc 1 y).filter Nat.Prime
def chunk (y : ℕ) := (Ioc y (y^2)).filter Nat.Prime
def bits (m : ℕ) : ℝ := (1/2)^m
def allowance (y m : ℕ) : ℝ := (y:ℝ)^(2*m+128)

theorem cut_ge (n : ℕ) : 2+n≤cut n := by
  induction n with
  | zero => simp [cut]
  | succ n ih => rw [cut]; nlinarith

theorem cut_two (n : ℕ) : 2≤cut n := by have := cut_ge n; omega

theorem prime_mem {q y : ℕ} (h : q∈primes y) : Nat.Prime q := (mem_filter.mp h).2

theorem chunk_mem {q y : ℕ} (h : q∈chunk y) : Nat.Prime q ∧ y<q ∧ q≤y^2 :=
  ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩

theorem split_primes {y : ℕ} (hy : 2≤y) :
    primes (y^2) = primes y ∪ chunk y := by
  have h₀ : y≤y^2 := by nlinarith
  ext q
  simp only [primes,chunk,mem_filter,mem_union,mem_Ioc]
  grind

theorem disjoint_primes (y : ℕ) : Disjoint (primes y) (chunk y) := by
  apply disjoint_left.mpr
  intro q hq hq'
  exact (chunk_mem hq').2.1.not_ge (mem_Ioc.mp (mem_filter.mp hq).1).2

theorem chunk_card (y : ℕ) (hy : 2≤y) : 1+((chunk y).card:ℝ) ≤ (↑(y^2:ℕ):ℝ) := by
  have h₀ := card_filter_le (Ioc y (y^2)) Nat.Prime
  rw [Nat.card_Ioc] at h₀
  have h₁ : y≤y^2 := by nlinarith
  unfold chunk
  exact_mod_cast (show 1+#((Ioc y (y^2)).filter Nat.Prime)≤y^2 by omega)

theorem initial : primes 2=({2}:Finset ℕ) := by decide

theorem bits_step (m : ℕ) :
    (bits (m+28)+2*(1/2)^(m+29))*8192^2≤bits m := by
  unfold bits
  rw [pow_add,pow_add]
  have h₀ : (0:ℝ)≤(1/2)^m := by positivity
  linarith

theorem allowance_step (y m : ℕ) (hy : 2≤y) :
    allowance y (m+28)*(1+((chunk y).card:ℝ))^(m+29)≤allowance (y^2) m := by
  unfold allowance
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (chunk_card y hy) (m+29)) (by positivity))
  rw [Nat.cast_pow,←pow_mul,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast show 1≤y by omega) (by omega)

private theorem weaken {i w : ℕ} {T : Finset ℕ} {ε E ε' E' : ℝ}
    (h : good i w T ε E) (ht : ∀ q∈T, Nat.Prime q)
    (he : ε≤ε') (hE : E≤E') : good i w T ε' E' := by
  intro d hd
  exact (h d hd).trans (add_le_add (mul_le_mul_of_nonneg_right he (main_nonneg ht w d)) hE)

theorem good_cut (i w n m : ℕ) :
    good i w (primes (cut n)) (bits m) (allowance (cut n) m) := by
  induction n generalizing m with
  | zero =>
    have hg := good_empty i w (bits (m+28)) (by unfold bits; positivity)
    have h₁ := block (T:=primes 2) hg (by simp) (fun _ => prime_mem) (by simp)
      (by unfold bits;positivity) (by norm_num) (by rw [initial]; norm_num) (m+29)
    rw [empty_union] at h₁
    refine weaken h₁ (fun _ => prime_mem) (bits_step m) ?_
    unfold allowance
    rw [initial,card_singleton,Nat.cast_one,one_mul,cut,Nat.cast_ofNat]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  | succ n ih =>
    let y := cut n
    have hy : 2≤y := cut_two n
    have ht : ∀ q ∈ chunk y, Nat.Prime q ∧ y<q ∧ q≤y^2 := fun _ h => chunk_mem h
    have h₁ := block (ih (m+28)) (fun _ => prime_mem) (fun _ h => (ht _ h).1)
      (disjoint_primes y) (by unfold bits;positivity) (by unfold allowance;positivity)
      (reciprocal_sum hy ht) (m+29)
    rw [←split_primes hy] at h₁
    exact weaken h₁ (fun _ => prime_mem) (bits_step m) (allowance_step y m hy)

theorem density_cut (n : ℕ) : 1 ≤ (cut n:ℝ)^13*density (primes (cut n)) := by
  induction n with
  | zero => rw [cut,initial]; norm_num [density]
  | succ n ih =>
    let y := cut n
    have hy := cut_two n
    have ht : ∀ q ∈ chunk y, Nat.Prime q ∧ y<q ∧ q≤y^2 := fun _ h => chunk_mem h
    have h₁ := inflation_bound (reciprocal_sum hy ht)
    have h₂ := density_inflation (T:=chunk y) (fun _ h => (ht _ h).1)
    have h₃ : 1≤density (chunk y)*(y:ℝ)^13 := by
      refine h₂.trans (mul_le_mul_of_nonneg_left (h₁.trans ?_) (density_nonneg (fun _ h => (ht _ h).1)))
      have hy' : (2:ℝ)≤y := by exact_mod_cast hy
      exact le_trans (by norm_num : (8192:ℝ)≤2^13) (pow_le_pow_left₀ (by norm_num) hy' 13)
    have h₄ := mul_le_mul ih h₃ zero_le_one (zero_le_one.trans ih)
    rw [cut,split_primes hy,show density (primes y ∪ chunk y) = density (primes y)*density (chunk y)
      by unfold density;rw [prod_union (disjoint_primes y)],Nat.cast_pow,←pow_mul]
    convert h₄ using 1
    · norm_num
    dsimp [y]
    ring

theorem survivors {w n : ℕ} (hw : cut n ^145≤w) (i : ℕ) :
    0<count i w 1 (primes (cut n)) := by
  have h₀ := cut_two n
  have h₁ := good_cut i w n 1 1 ⟨by decide,fun q _ => Nat.coprime_one_left _⟩
  have h₂ := (abs_le.mp h₁).1
  have h₃ := density_cut n
  unfold bits err main allowance at h₂
  norm_num at h₂
  let y : ℝ := cut n
  have hy : (2:ℝ)≤y := by unfold y; exact_mod_cast h₀
  have hd : 0≤density (primes (cut n)) := density_nonneg (fun _ => prime_mem)
  have h₄ : y^145≤w := by unfold y;exact_mod_cast hw
  have h₅ : 4*y^130 ≤ (w:ℝ)*density (primes (cut n)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h₄ hd)
    have h₆ : 4≤y^2 := by nlinarith
    have h₇ : 4*y^130≤y^132 :=
      (mul_le_mul_of_nonneg_right h₆ (by positivity : 0≤y^130)).trans_eq (by ring)
    exact h₇.trans ((le_mul_of_one_le_right (show 0≤y^132 by positivity) h₃).trans_eq
      (by dsimp [y];ring))
  have h₆ : 0<y^130 := by positivity
  unfold y at h₅ h₆
  linarith only [h₂,h₅,h₆]

#print axioms good_cut
#print axioms survivors
end A211384Wide.Sieve
