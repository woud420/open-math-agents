import A211384WideRough
import A211384BoxUpper

/-!
# Lower bounds on the width of a final interval by quotients of multiples

At t and t−1 compare a(kt)/a(t) and a(k(t−1))/a(t−1).
An increase costs at least a(t−1), equality costs the multiplier,
and a decrease forces a large rounding increment at t.
The small-prime-divisor-sum lemma makes the last event testable
without a prime in the short interval.
-/

noncomputable section
namespace A211384Wide
open Finset Filter Topology A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2500000

private theorem interval_cost {u v x y A B C W Z : ℕ}
    (hx : 0<x) (hxy : x<y) (h : x*u<y*v) (h₁ : B≤x*u) (h₂ : y*v≤A)
    (h₃ : y≤C) (h₄ : A≤B+W) (h₅ : y≤x+Z) :
    x≤W ∨ A≤(C+1)*W ∨ x^2<A*Z := by
  rcases lt_trichotomy u v with hu|hu|hu
  · left
    have h₆ := Nat.mul_le_mul_left x (show u+1≤v by omega)
    rw [Nat.mul_succ] at h₆
    have h₇ := Nat.mul_le_mul_right v hxy.le
    omega
  · right;left
    have h₆ := Nat.mul_le_mul_right u (show x+1≤y by omega)
    rw [add_mul,one_mul,hu] at h₆
    rw [hu] at h₁
    have h₇ := Nat.mul_le_mul h₃ (show v≤W by omega)
    rw [add_mul,one_mul]
    omega
  right;right
  have h₆ := Nat.mul_le_mul_left x (show v+1≤u by omega)
  rw [Nat.mul_succ] at h₆
  have h₇ := Nat.mul_le_mul_right v h₅
  rw [add_mul] at h₇
  have h₈ := Nat.mul_lt_mul_of_pos_left (show x<Z*v by omega) hx
  rw [sq]
  refine h₈.trans_le ?_
  rw [mul_left_comm,mul_comm Z]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hxy.le).trans h₂)

theorem quotient_cost {k t i j n b W : ℕ} (hk : 0<k)
    (hi : 2≤ i) (hit : i<t) (htj : t≤j) (hb : b≤k*i) (hj : k*j≤n)
    (hW : a n≤a b+W) :
    a i≤W ∨ a n≤(a j+1)*W ∨ a i^2<a n * t.properDivisors.lcm a := by
  obtain ⟨u,hu⟩ := term_dvd (dvd_mul_left (t-1) k)
  obtain ⟨v,hv⟩ := term_dvd (dvd_mul_left t k)
  have hx := pos (t-1) (by omega)
  have h₀ : k*(t-1)<k*t := Nat.mul_lt_mul_of_pos_left (by omega) hk
  have h₁ := SuperGrowth.increasing h₀
  have h₂ := SuperGrowth.increasing.monotone (hb.trans (Nat.mul_le_mul_left k
    (show i≤t-1 by omega)))
  have h₃ := SuperGrowth.increasing.monotone ((Nat.mul_le_mul_left k htj).trans hj)
  rw [hu,hv] at h₁
  rw [hu] at h₂
  rw [hv] at h₃
  have h₄ : a t ≤ a (t-1)+t.properDivisors.lcm a := by
    rw [recurrence t (by omega), add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₅ := SuperGrowth.increasing.monotone (show i≤t-1 by omega)
  rcases interval_cost hx (SuperGrowth.increasing (by omega)) h₁ h₂ h₃
    (SuperGrowth.increasing.monotone htj) hW h₄ with h|h|h
  · exact .inl (h₅.trans h)
  · exact .inr (.inl h)
  exact .inr (.inr ((Nat.pow_le_pow_left h₅ _).trans_lt h))

def envelope (α C : ℝ) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0< i → i≤n → L i * (n:ℝ)^α ≤ C*L n * (i:ℝ)^α

theorem modulus_bound {α C : ℝ} {t n : ℕ} (ha : 0<α) (hc : 0<C)
    (ht : 0<t) (hn : t≤n) (he : envelope α C n) :
    M t ≤ C*L n * slope α t := by
  have h₁ (r : ℕ) (hr : r∈t.primeFactors) : 0<t/r := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.div_pos (Nat.le_of_dvd ht hd) hp.pos
  have h₂ (r : ℕ) (hr : r∈t.primeFactors) : 0<a (t/r) := pos _ (h₁ r hr)
  have h₃ : 0<∏ r ∈ t.primeFactors, a (t/r) := prod_pos h₂
  have h₄ : t.properDivisors.lcm a ∣ ∏ r ∈ t.primeFactors, a (t/r) :=
    lcm_dvd_of_cofactors (fun r hr => dvd_prod_of_mem _ hr) ht
  have h₅ : M t ≤ Real.log ((∏ r ∈ t.primeFactors, a (t/r) : ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast mpos (n:=t)) (by exact_mod_cast Nat.le_of_dvd h₃ h₄)
  rw [Nat.cast_prod,Real.log_prod (fun r hr => by exact_mod_cast (h₂ _ hr).ne')] at h₅
  refine h₅.trans ?_
  unfold slope
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hr₀ := (Nat.prime_of_mem_primeFactors hr).pos
  have hn₀ := ht.trans_le hn
  have h₆ := he _ (h₁ r hr) ((Nat.div_le_self ..).trans hn)
  have h₇ : 0≤L n := Real.log_nonneg (by exact_mod_cast pos n hn₀)
  have h₈ : (((t/r:ℕ):ℝ)^α)*(r:ℝ)^α ≤ (n:ℝ)^α := by
    rw [←Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.div_mul_le_self t r).trans hn) ha.le
  unfold weight
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  change L (t/r) * _ ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : 0<(n:ℝ)^α)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h₆ (by positivity)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₈ (by positivity))

private theorem small_modulus {α ε C : ℝ} {k t i j n b W : ℕ}
    (ha : 0<α) (hc : 0<C)
    (hk : 0<k) (hi : 2≤ i) (hit : i<t) (htj : t≤j) (hb : b≤k*i) (hj : k*j≤n)
    (hW : a n≤a b+W) (he : envelope α C n) (hs : slope α t < ε/C) :
    a i ≤ W ∨ a n ≤ (a j+1)*W ∨ 2*L i < (1+ε)*L n := by
  refine (quotient_cost hk hi hit htj hb hj hW).imp_right (Or.imp_right fun h => ?_)
  have hn : j≤n := (Nat.le_mul_of_pos_left _ hk).trans hj
  have hl := modulus_bound ha hc (show 0<t by omega) (htj.trans hn) he
  have hi₀ := pos i (by omega)
  have hn₀ := pos n (by omega)
  have h₀ : 0≤L n := Real.log_nonneg (by exact_mod_cast hn₀)
  have h₁ := Real.log_lt_log (by exact_mod_cast pow_pos hi₀ 2 : (0:ℝ)< ↑(a i^2:ℕ))
    (by exact_mod_cast h : ↑(a i^2:ℕ)<(↑(a n*t.properDivisors.lcm a:ℕ):ℝ))
  rw [Nat.cast_pow,Nat.cast_mul,Real.log_pow,Real.log_mul (by positivity)
    (by exact_mod_cast (mpos (n:=t)).ne')] at h₁
  change (↑(2:ℕ):ℝ)*L i < L n + M t at h₁
  norm_num at h₁
  rw [lt_div_iff₀ hc] at hs
  linarith only [h₁,hl,mul_le_mul_of_nonneg_left hs.le h₀]

theorem cost {α ε C : ℝ} (ha : 0<α) (he : 0<ε) (hc : 0<C) :
    ∀ᶠ w : ℕ in atTop, ∀ k i n b W : ℕ, 0<k → 2≤ i → i+w≤w^4 →
      b≤k*i → k*(i+w)≤n → a n≤a b+W → envelope α C n →
      a i≤W ∨ a n≤(a (i+w)+1)*W ∨ 2*L i<(1+ε)*L n := by
  filter_upwards [rough ha (div_pos he hc)] with w hw k i n b W hk hi hiw hb hn hW hC
  obtain ⟨t,hit,htj,hs⟩ := hw i hiw
  exact small_modulus ha hc hk hi hit htj hb hn hW hC hs

#print axioms cost
end A211384Wide
