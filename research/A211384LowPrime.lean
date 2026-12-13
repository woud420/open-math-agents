import A211384LowFresh

/-!
# A low-multiplicity prime above a logarithmic cutoff

If A is at least 4^(100 n), a product of distinct primes exceeding
A^(1/100) cannot be supported below n. The prime beyond n must enter
through one of the sequence's rounding multipliers. An arbitrary
excluded factor Z is allowed by adjusting the threshold to (4^n Z)^100.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1300000

theorem above {A T S Z k n : ℕ} (hs : 0 < S) (hz : 0 < Z)
    (h : A < mass T S k ^ 100) (hn : (4^n*Z)^100 ≤ A) :
    ∃ r : ℕ, n < r ∧ r.Prime ∧ r ∣ T ∧ ¬r ∣ S ∧ ¬r ∣ Z ∧ T.factorization r ≤ k := by
  by_contra! hno
  have hd : mass T S k ∣ primorial n * Z := by
    apply mass_dvd
    intro r hr
    obtain ⟨hp,hd,ho,hk⟩ := mem hs hr
    by_cases h₀ : r ≤ n
    · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h₀) _
    by_cases h₁ : r ∣ Z
    · exact dvd_mul_of_dvd_right h₁ _
    exact ((hno r (by omega) hp hd ho h₁).not_ge hk).elim
  have hm := (Nat.le_of_dvd (Nat.mul_pos (primorial_pos n) hz) hd).trans
    (Nat.mul_le_mul_right _ (primorial_le_four_pow n))
  exact h.not_ge ((Nat.pow_le_pow_left hm _).trans hn)

theorem large_prime {A T S k n : ℕ} (hs : 0 < S)
    (h : A < mass T S k ^ 100) (hn : 4^(100*n) ≤ A) :
    ∃ r : ℕ, n < r ∧ r.Prime ∧ r ∣ T ∧ ¬r ∣ S ∧ T.factorization r ≤ k := by
  rw [mul_comm 100 n,pow_mul] at hn
  obtain ⟨r,h₀,h₁,h₂,h₃,_,h₄⟩ := above hs (show 0 < 1 by decide) h
    (n:=n) (by rw [mul_one]; exact hn)
  exact ⟨r,h₀,h₁,h₂,h₃,h₄⟩

theorem multiplier {p U k n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100)
    (hn : 4^(100*n) ≤ a (p^2)) :
    let N := p^2-1
    let T := a (p^2)*a N
    ∃ r : ℕ, n < r ∧ r.Prime ∧ ¬r ∣ a p*a (p-1) ∧
      0 < T.factorization r ∧ T.factorization r ≤ k ∧
      (r ∣ U ∨ ∃ d ∈ eligible p, r ∣ round d ∧ ¬r ∣ before N d ∧
        n * modulus d ≤ a (d-1)) := by
  intro N T
  have hx := positive p hp.pos
  have hy := positive (p-1) (by omega)
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hn' : 3 ≤ N := by unfold N; omega
  have ht : 0 < T := Nat.mul_pos (positive _ (by omega)) (positive N (by omega))
  obtain ⟨r,h₀,hr,hd,ho,hk⟩ := large_prime (Nat.mul_pos hx hy) h hn
  refine ⟨r,h₀,hr,ho,hr.factorization_pos_of_dvd ht.ne' hd,hk,?_⟩
  rcases hr.dvd_mul.mp hd with hd|hd
  · rw [ha] at hd
    exact Or.inl ((hr.dvd_mul.mp hd).resolve_left (fun h => ho (dvd_mul_of_dvd_left h _)))
  obtain ⟨d,h₁,h₂,h₃⟩ := first hp hp3 hr hd (fun h => ho (dvd_mul_of_dvd_right h _))
  refine Or.inr ⟨d,h₁,h₂,h₃,?_⟩
  have h₄ := Nat.le_of_dvd (show 0 < round d from Nat.succ_pos _) h₂
  unfold round at h₄
  exact (Nat.mul_le_mul_right _ (Nat.le_of_succ_le_succ (h₀.trans_le h₄))).trans
    (Nat.div_mul_le_self _ _)

theorem inherited_cut {p k n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100)
    (hn : 4^(100*n) ≤ a (p^2)) :
    let A := a (p^2)
    let B := a (p^2-1)
    let C := a (p*(p-1))
    let X := a p
    let Y := a (p-1)
    ∃ L w : ℕ, C = X*Y*L ∧ A = C+X*(Y*w+1) ∧
      (n < Nat.gcd L ((Y*w+1)*(X*w+1)) ∨
        ∃ r : ℕ, n < r ∧ r.Prime ∧ r ∣ A*B ∧ ¬r ∣ C ∧ (A*B).factorization r ≤ k) := by
  intro A B C X Y
  obtain ⟨L,w,hL,hC,hB,hW,hA⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have hx := positive p hp.pos
  have hy := positive (p-1) (by omega)
  have hc : C = X*Y*L := by unfold C X Y; rw [hC]; ring
  refine ⟨L,w,hc,hW,?_⟩
  obtain ⟨r,h₀,hr,hd,ho,hk⟩ := large_prime (Nat.mul_pos hx hy) h hn
  by_cases hrc : r ∣ C
  · left
    rw [hc] at hrc
    have hrL := (hr.dvd_mul.mp hrc).resolve_left ho
    have ht := positive (p^2) (pow_pos hp.pos 2)
    have hb := positive (p^2-1) (show 0 < p^2-1 by
      have : 9 ≤ p^2 := by nlinarith
      omega)
    have hrm := inherit (Nat.mul_pos ht hb) dvd_rfl hr hd ho hk
    exact h₀.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hL)
      ((Nat.dvd_gcd hrm hrL).trans (inherited hx hy hA hB)))
  exact Or.inr ⟨r,h₀,hr,hd,hrc,hk⟩

end A211384LowMass
