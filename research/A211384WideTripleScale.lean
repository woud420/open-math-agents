import A211384WideTripleBlock

/-!
# A block of three simultaneously rough numbers

A surviving multiple of six has form 6u. The three numbers
u, 6u−1 and 6u+1 have only large prime divisors, since we
start in the residue class 6 mod 36 to avoid two and three.
-/

noncomputable section
namespace A211384Wide.Triple
open Finset
open Sieve (cut cut_two cut_ge chunk bits)
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 5000

def large (y : ℕ) := (Ioc 4 y).filter Nat.Prime
def allowance (y m : ℕ) : ℝ := (y:ℝ)^(3*m+630)

theorem initial : large 4=∅ := by decide

theorem split {y : ℕ} (hy : 4≤y) :
    large (y^2) = large y ∪ chunk y := by
  have h₀ : y≤y^2 := by nlinarith
  ext q
  simp only [large,Sieve.chunk,mem_filter,mem_union,mem_Ioc]
  grind

theorem disjoint (y : ℕ) : Disjoint (large y) (chunk y) := by
  apply disjoint_left.mpr
  intro q hq hq'
  exact (Sieve.chunk_mem hq').2.1.not_ge (mem_Ioc.mp (mem_filter.mp hq).1).2

theorem large_valid (y : ℕ) : valid (large y) :=
  fun _ h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).1⟩

theorem chunk_valid {y : ℕ} (hy : 4≤y) : valid (chunk y) :=
  fun _ h => ⟨(Sieve.chunk_mem h).1,hy.trans_lt (Sieve.chunk_mem h).2.1⟩

theorem chunk_card (y : ℕ) (hy : 4≤y) : 1+3*((chunk y).card:ℝ) ≤ (y:ℝ)^3 := by
  have h₀ := Sieve.chunk_card y (by omega)
  rw [Nat.cast_pow] at h₀
  have h₁ : (4:ℝ)≤y := by exact_mod_cast hy
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (y:ℝ))]

theorem cut_four (n : ℕ) : 4≤cut (n+1) := by
  rw [Sieve.cut]
  exact (by decide : 4≤2^2).trans (Nat.pow_le_pow_left (cut_two _) _)

theorem bits_step (m : ℕ) :
    (bits (m+104)+2*(1/2)^(m+105))*(2^51)^2≤bits m := by
  unfold Sieve.bits
  rw [pow_add,pow_add]
  have h₀ : (0:ℝ)≤(1/2)^m := by positivity
  linarith

theorem allowance_step (y m : ℕ) (hy : 4≤y) :
    allowance y (m+104)*(1+3*((chunk y).card:ℝ))^(m+105)≤allowance (y^2) m := by
  unfold allowance
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (chunk_card y hy) (m+105)) (by positivity))
  rw [Nat.cast_pow,←pow_mul,←pow_add,←pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast show 1≤y by omega) (by omega)

private theorem weaken {i w : ℕ} {T : Finset ℕ} {ε E ε' E' : ℝ}
    (h : good i w T ε E) (ht : valid T)
    (he : ε≤ε') (hE : E≤E') : good i w T ε' E' := by
  intro d r hd
  exact (h d r hd).trans (add_le_add (mul_le_mul_of_nonneg_right he (main_nonneg ht w d)) hE)

theorem good_cut (i w n m : ℕ) :
    good i w (large (cut (n+1))) (bits m) (allowance (cut (n+1)) m) := by
  induction n generalizing m with
  | zero =>
    rw [show cut (0+1)=4 by rfl,initial]
    exact weaken (good_empty i w (bits m) (by unfold Sieve.bits;positivity))
      (by unfold valid;simp) le_rfl (by unfold allowance; exact one_le_pow₀ (by norm_num))
  | succ n ih =>
    let y := cut (n+1)
    have hy : 4≤y := cut_four n
    have h₁ := block (ih (m+104)) (large_valid _) (chunk_valid hy)
      (disjoint y) (by unfold Sieve.bits;positivity) (by unfold allowance;positivity)
      (Sieve.reciprocal_sum (by omega) (fun _ h => Sieve.chunk_mem h)) (m+105)
    rw [←split hy] at h₁
    exact weaken h₁ (large_valid _) (bits_step m) (allowance_step y m hy)

theorem density_cut (n : ℕ) : 1 ≤ (cut (n+1):ℝ)^26*density (large (cut (n+1))) := by
  induction n with
  | zero => rw [show cut (0+1)=4 by rfl,initial];norm_num [density]
  | succ n ih =>
    let y := cut (n+1)
    have hy : 4≤y := cut_four n
    have h₁ := inflation_bound (Sieve.reciprocal_sum (y:=y) (T:=chunk y) (by omega)
      (fun _ h => Sieve.chunk_mem h))
    have h₂ := density_inflation (chunk_valid hy)
    have h₃ : 1≤density (chunk y)*(y:ℝ)^26 := by
      refine h₂.trans (mul_le_mul_of_nonneg_left (h₁.trans ?_) (density_nonneg (chunk_valid hy)))
      have hy' : (4:ℝ)≤y := by exact_mod_cast hy
      exact le_trans (by norm_num : (2:ℝ)^51≤4^26) (pow_le_pow_left₀ (by norm_num) hy' 26)
    have h₄ := mul_le_mul ih h₃ zero_le_one (zero_le_one.trans ih)
    rw [Sieve.cut,split hy,show density (large y ∪ chunk y) = density (large y)*density (chunk y)
      by unfold density;rw [prod_union (disjoint y)],Nat.cast_pow,←pow_mul]
    convert h₄ using 1
    · norm_num
    dsimp [y]
    ring

private theorem avoids (n : ℕ) : Sieve.regular (large (cut (n+1))) 36 := by
  refine ⟨by decide,fun q hq => ?_⟩
  obtain ⟨hp,hq'⟩ := large_valid _ q hq
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro h
  rw [show 36=2*2*3*3 by decide] at h
  simp only [hp.dvd_mul] at h
  have h₂ : ¬ q∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h;omega
  have h₃ : ¬ q∣3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h;omega
  tauto

theorem survivors_mod {w n : ℕ} (hw : cut (n+1) ^663≤w) (i r : ℕ) :
    0<count i w 36 r (large (cut (n+1))) := by
  have h₀ := cut_four n
  have h₁ := good_cut i w n 1 36 r (avoids n)
  have h₂ := (abs_le.mp h₁).1
  have h₃ := density_cut n
  unfold Sieve.bits err main allowance at h₂
  norm_num at h₂
  let y : ℝ := cut (n+1)
  have hy : (4:ℝ)≤y := by unfold y;exact_mod_cast h₀
  have hd := density_nonneg (large_valid (cut (n+1)))
  have h₄ : y^663≤w := by unfold y;exact_mod_cast hw
  have h₅ : 256*y^633 ≤ (w:ℝ)*density (large (cut (n+1))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h₄ hd)
    have h₆ : 256≤y^4 :=
      (by norm_num : (256:ℝ)≤4^4).trans (pow_le_pow_left₀ (by norm_num) hy _)
    have h₇ : 256*y^633≤y^637 :=
      (mul_le_mul_of_nonneg_right h₆ (by positivity : 0≤y^633)).trans_eq (by ring)
    exact h₇.trans ((le_mul_of_one_le_right (show 0≤y^637 by positivity) h₃).trans_eq
      (by dsimp [y];ring))
  have h₆ : 0<y^633 := by positivity
  unfold y at h₅ h₆
  linarith only [h₂,h₅,h₆]

theorem survivors {w n : ℕ} (hw : cut (n+1) ^663≤w) (i : ℕ) :
    0<count i w 36 6 (large (cut (n+1))) := survivors_mod hw i 6

#print axioms survivors
end A211384Wide.Triple
