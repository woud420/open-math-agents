import A211384TriPrimeCost
import A211384EdgeSemiReset

/-!
# Earlier small quotients for a repeated prime
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

open A211384Universal.Budget

variable {n p q : ℕ}

theorem semiprime_step (hp : p.Prime) (hq : q.Prime)
    (hp₀ : 3 ≤ p) (hq₀ : 3 ≤ q) (h : 3 ∣ a (q*p)) :
    3*M (q*p) ≤ a (q*p) ∧ 2*a (q*p) ≤ 3*a (q*p-1) := by
  have hn := Nat.mul_le_mul hq₀ hp₀
  have h₀ : ¬ 3∣M (q*p) := by
    intro hd
    have hh := (hd.trans (semi_upper hq hp)).trans (Nat.lcm_dvd_mul (a q) (a p))
    exact (Nat.prime_three.dvd_mul.mp hh).elim
      (three_not_prime_term hq hq₀) (three_not_prime_term hp hp₀)
  obtain ⟨r,hr⟩ := modulus_dvd (show 3 ≤ q*p by omega)
  rw [hr] at h
  have h₁ := (Nat.prime_three.dvd_mul.mp h).resolve_left h₀
  have h₂ := pos _ (show 0 < q*p by omega)
  rw [hr] at h₂
  have h₃ := Nat.le_of_dvd (Nat.pos_of_mul_pos_left h₂) h₁
  have h₄ : 3*M (q*p) ≤ a (q*p) := by rw [hr,mul_comm];exact Nat.mul_le_mul_left _ h₃
  exact ⟨h₄,by have := greedy (q*p) (by omega);omega⟩

theorem semiprime_previous (hp : p.Prime) (hq : q.Prime)
    (hp₀ : 3 ≤ p) (hq₀ : 3 ≤ q)
    (hv : mult 2 (q*p)=2 ∨ mult 2 (q*p)=4) :
    3 ∣ a (q*p) ∧ 3*M (q*p) ≤ a (q*p) ∧
      2*mult 2 (q*p-1) < 3*mult 2 (q*p) := by
  have hn := Nat.mul_le_mul hq₀ hp₀
  have h₀ := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 (q*p)))
  rw [mult_eq 2 (q*p)] at h₀
  have h₁ := (Nat.prime_three.dvd_mul.mp h₀).resolve_left (by omega)
  obtain ⟨h₂,h₃⟩ := semiprime_step hp hq hp₀ hq₀ h₁
  have h₄ := increasing (show 2*(q*p-1)<2*(q*p) by omega)
  have h₅ := Nat.mul_le_mul_left (mult 2 (q*p)) h₃
  rw [mult_eq 2 (q*p-1),mult_eq 2 (q*p)] at h₄
  rw [mul_left_comm _ 2,mul_left_comm _ 3] at h₅
  refine ⟨h₁,h₂,Nat.lt_of_mul_lt_mul_right (a:=a (q*p-1)) ?_⟩
  rw [mul_assoc,mul_assoc]
  omega

theorem repeated_prime_drop (hp : p.Prime) (hq : q.Prime)
    (hp₀ : 5 ≤ p) (hq₀ : 3 ≤ q) (hb : (mult p p).Prime)
    (hv : mult 2 (p*q*p)=2) (hw : 2 < mult 2 (p*q*p-1)) :
    M (p*q*p)=mult p p*a (q*p) ∧
    3 ∣ a (q*p) ∧ 3*M (q*p) ≤ a (q*p) ∧ OddCross (q*p) ∧
    ((mult 2 (q*p)=2 ∧ mult 2 (q*p-1)=2) ∨
      (mult 2 (q*p)=4 ∧ mult 2 (q*p-1) ≤ 5 ∧
        a (p*q*p)=2*M (p*q*p) ∧ mult 2 (p*q*p-1)=3)) := by
  have h : TwoBases p q p := by simpa using raised hp hq 1
  have hs := Nat.mul_le_mul hq₀ hp₀
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp₀ hq₀) hp₀
  have h₀ := prime_cost h hp₀ (by omega) hb hv hw
  have h₁ := prime_top_drop h hp₀ (by omega) (by rwa [h₀]) hv hw
  obtain ⟨h₂,h₃,h₄⟩ := semiprime_previous hp hq (by omega) hq₀ (h₁.imp_right And.left)
  refine ⟨by rw [top_eq h,h₀],h₂,h₃,?_,?_⟩
  · by_contra he
    have ho : ¬2∣q*p := by
      intro ht
      rcases Nat.prime_two.dvd_mul.mp ht with hh|hh
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hh;omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh;omega
    have h₅ := odd_floor he (show 8 ≤ q*p by omega) le_rfl
    rw [limit,if_neg ho] at h₅
    omega
  have := mult_lower (show 0<q*p-1 by omega) 2
  omega

end A211384Tri
#print axioms A211384Tri.semiprime_step
#print axioms A211384Tri.semiprime_previous
#print axioms A211384Tri.repeated_prime_drop
