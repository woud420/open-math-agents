import A211384SuperTripleDualDilations

/-!
# Distinct prime multipliers and distinct earlier indices

The entire collection of drops lies in (p²,p²+p). Any two distinct
selected prime multipliers have different products there, because
a cofactor in (p,7p/5] cannot contain a prime in [3p/4,5p/6].
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q k l u t K : ℕ}

theorem in_block (hK : 0<K) :
    ∀ᶠ p : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ i,
      (f i).Prime ∧ 3*p≤4*f i ∧ 6*f i≤5*p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_block (by omega : 0<19*K) K)
  filter_upwards [eventually_ge_atTop (24*K*(N+20))] with p hp
  let n := p/(24*K)
  have hm : N+20≤n := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  obtain ⟨f,hf⟩ := hN n (by omega)
  have h₁ : 24*K*n ≤ p := Nat.mul_div_le ..
  have h₂ : p < 24*K*(n+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₃ : 20*K ≤ K*n := by rw [mul_comm];exact Nat.mul_le_mul_left K (by omega)
  rw [mul_add,mul_one,mul_assoc] at h₂
  rw [mul_assoc] at h₁
  refine ⟨f,fun i => ?_⟩
  have h := hf i
  rw [show 19*K+K=20*K by omega,mul_assoc,mul_assoc] at h
  exact ⟨h.1,by omega,by omega⟩

theorem unique_prime (hk : k.Prime) (hl : l.Prime) (hk₀ : 3*p≤4*k)
    (hk₁ : 6*k≤5*p) (hu : p<u) (hu' : 5*u≤7*p) (he : k*t=l*u) : k=l := by
  have h : k∣l*u := he ▸ dvd_mul_right k t
  rcases hk.dvd_mul.mp h with h₁|⟨v,hv⟩
  · exact (Nat.prime_dvd_prime_iff_eq hk hl).mp h₁
  have hv' : 2≤v := by
    by_contra! h
    have := Nat.mul_le_mul_left k (show v≤1 by omega)
    omega
  have := Nat.mul_le_mul_left k hv'
  omega

theorem distinct (hK : 0<K) (B C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q, p.Prime → q.Prime → p<q → q≤2*p →
    Q 2 (p*q)≤C → Q 2 (p*q)<Q 2 (p*q-1) →
    ∃ f z : Fin K ↪ ℕ, ∀ i, (f i).Prime ∧ p^2<z i ∧ z i<p*q ∧ z i<p^2+p ∧
      Q 2 (z i)≤C^4 ∧ ∃ t, q<t ∧ z i=f i*t ∧ B*Q 2 (z i)<Q 2 t := by
  filter_upwards [dilations B C,in_block hK,eventually_ge_atTop 20] with p hw h h₈ q hp hq ho hu hv hh
  obtain ⟨f,hf⟩ := h
  choose t ht ht₁ ht₂ ht₃ ht₄ ht₅ using fun i =>
    hw q hp hq ho hu hv hh (f i) (hf i).2.1 (hf i).2.2
  have h₆ (i) : 5*t i≤7*p := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    have h₇ := Nat.mul_le_mul_right (t i) (hf i).2.1
    nlinarith only [ht₃ i,h₇,(hf i).2.2,Nat.mul_le_mul_left p h₈,Nat.zero_le p]
  have hin : Function.Injective (fun i => f i*t i) := by
    intro i j he
    exact f.injective (unique_prime (hf i).1 (hf j).1 (hf i).2.1 (hf i).2.2
      (ho.trans (ht j)) (h₆ j) he)
  exact ⟨f,⟨_,hin⟩,fun i => ⟨(hf i).1,ht₁ i,ht₂ i,
    (ht₃ i).trans_lt (Nat.add_lt_add_left (by have := (hf i).2.2;omega : f i<p) (p^2)),
    ht₄ i,t i,ht i,rfl,ht₅ i⟩⟩

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.in_block
#print axioms SuperGrowth.Triple.Dual.unique_prime
#print axioms SuperGrowth.Triple.Dual.distinct
