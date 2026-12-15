import A211384ScaleFall
import A211384ProngFall

/-!
# Every sufficiently late doubling interval of quotient two has a complex starting index
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Prong
set_option maxHeartbeats 2000000

theorem at_start {n : ℕ} (hn : 8≤n) (hf : Fall n) :
    3*a (n-1)<2*a n ∧ (a n=M n ∨ a n=2*M n) ∧
    (∀ p k, Nat.Prime p → n≠p^k) ∧
    (∀ p q, Nat.Prime p → Nat.Prime q → n=p*q → 2∣n) := by
  obtain ⟨h₀,h₁⟩ := hf
  rw [mult_eq 2 n] at h₀
  rw [mult_eq 2 (n-1)] at h₁
  exact drop_two hn (Nat.eq_of_mul_eq_mul_right (pos _ (by omega)) h₀)
    (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega)))

theorem three_factors :
    ∀ᶠ n : ℕ in atTop, Fall n →
      (∀ r k, Nat.Prime r → n≠r^k) ∧
      (∀ p q, Nat.Prime p → Nat.Prime q → n≠p*q) := by
  filter_upwards [eventually_ge_atTop 8,large_factor 2] with n hn h hf
  obtain ⟨_,_,h₀,h₁⟩ := at_start hn hf
  refine ⟨h₀,fun p q hp hq he => ?_⟩
  have h₂ := h₁ p q hp hq he
  rw [he] at h₂
  rcases Nat.prime_two.dvd_mul.mp h₂ with h₃|h₃
  · have h₄ : 2=p := ((Nat.dvd_prime hp).mp h₃).resolve_left (by decide)
    have := h hf 2 q 0 Nat.prime_two hq (by simpa [h₄] using he)
    omega
  have h₄ : 2=q := ((Nat.dvd_prime hq).mp h₃).resolve_left (by decide)
  have := h hf 2 p 0 Nat.prime_two hp (by simpa [h₄,mul_comm] using he)
  omega

theorem origin (B : ℕ) :
    ∀ᶠ e : ℕ in atTop, a (2*e)=2*a e →
    ∃ n, 8≤n ∧ n≤e ∧ Fall n ∧ 3*a (n-1)<2*a n ∧
      (a n=M n ∨ a n=2*M n) ∧
      (∀ p k, Nat.Prime p → n≠p^k) ∧
      (∀ p q, Nat.Prime p → Nat.Prime q → n≠p*q) ∧
      (∀ q r k : ℕ, q.Prime → r.Prime → n=q^(k+1)*r → B<q^(k+1)) ∧
      (∀ t, n≤t → t≤e → a (2*t)=2*a t ∧ 3∣a t ∧ ¬t.Prime) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (three_factors.and (large_factor B))
  obtain ⟨s,hs,hp⟩ := Nat.exists_infinite_primes N
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop s] with e he he' h
  rw [mult_eq 2 e] at h
  obtain ⟨n,hn,hl,hd,ht⟩ := entry he (Nat.eq_of_mul_eq_mul_right (pos _ (by omega)) h)
  have h₀ : N≤n := by
    by_contra! hh
    exact (ht s (by omega) he').2.2 hp
  have hf : Fall n := by
    unfold Fall
    rw [mult_eq 2 n,mult_eq 2 (n-1),(ht n le_rfl hl).1]
    exact ⟨rfl,Nat.mul_le_mul_right _ hd⟩
  obtain ⟨hg,hM,_⟩ := at_start hn hf
  obtain ⟨hr,hq⟩ := (hN n h₀).1 hf
  refine ⟨n,hn,hl,hf,hg,hM,hr,hq,(hN n h₀).2 hf,fun t hl' ht' => ?_⟩
  rw [mult_eq 2 t,(ht t hl' ht').1]
  exact ⟨rfl,(ht t hl' ht').2⟩

#print axioms three_factors
#print axioms origin
end A211384Scale
