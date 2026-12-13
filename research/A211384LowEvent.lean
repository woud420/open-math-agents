import A211384LowMany

/-!
# Reduction from eventual mass and square growth to large rounding factors

The two eventual inputs are stated as hypotheses, keeping this module
independent of Lean-version-specific imports.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset Filter

set_option maxHeartbeats 1350000

theorem logarithmic {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100) :
    let N := p^2-1
    let T := a (p^2)*a N
    ∃ r : ℕ, a (p^2) < 4^(100*r) ∧ r.Prime ∧ ¬r ∣ a p*a (p-1) ∧
      0 < T.factorization r ∧ T.factorization r ≤ k ∧
      (r ∣ U ∨ ∃ d ∈ eligible p, r ∣ round d ∧ ¬r ∣ before N d ∧
        (r-1) * modulus d ≤ a (d-1)) := by
  intro N T
  let base : ℕ := 4^100
  let n := Nat.log base (a (p^2))
  have ht : 0 < a (p^2) := positive _ (pow_pos hp.pos 2)
  have hn : 4^(100*n) ≤ a (p^2) := by
    rw [pow_mul]
    exact Nat.pow_log_le_self base ht.ne'
  obtain ⟨r,hr,hpr,ho,h₀,h₁,h₂⟩ := multiplier hp hp3 ha h hn
  have hbase : 1 < base := Nat.one_lt_pow (by decide) (by decide)
  have hlt : a (p^2) < 4^(100*r) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hbase _).trans_le (Nat.pow_le_pow_right
      (by omega : 0 < base) hr)
  refine ⟨r,hlt,hpr,ho,h₀,h₁,?_⟩
  rcases h₂ with h₂|⟨d,hd,hdv,hno,_⟩
  · exact Or.inl h₂
  refine Or.inr ⟨d,hd,hdv,hno,?_⟩
  have h₃ := Nat.le_of_dvd (show 0 < round d from Nat.succ_pos _) hdv
  unfold round at h₃
  have h₄ := Nat.sub_le_sub_right h₃ 1
  rw [Nat.add_sub_cancel] at h₄
  exact (Nat.mul_le_mul_right _ h₄).trans (Nat.div_mul_le_self _ _)

theorem eventual_logarithmic
    (hstrict : ∀ᶠ p : ℕ in atTop, p.Prime → (a p)^2 < a (p^2))
    (hmass : ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      (a p % 54 = 1 ∧ a (p^2) = (a p)^2) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 6 ^ 100) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let N := p^2-1
      let T := a (p^2)*a N
      ∃ H r : ℕ, 1 < H ∧ a (p^2) = a p*(a (p-1)*H+1) ∧
        a (p^2) < 4^(100*r) ∧ r.Prime ∧ ¬r ∣ a p*a (p-1) ∧
        0 < T.factorization r ∧ T.factorization r ≤ 6 ∧
        (r ∣ a (p-1)*H+1 ∨ ∃ d ∈ eligible p, r ∣ round d ∧ ¬r ∣ before N d ∧
          (r-1) * modulus d ≤ a (d-1)) := by
  filter_upwards [hstrict,hmass,eventually_ge_atTop 3] with p hs hm hp3 hp hu
  have h₀ := hs hp
  have h₁ := (hm hp hu).resolve_left (fun h => h₀.ne h.2.symm)
  obtain ⟨L,w,hL,_,_,_,ha⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have hh : 1 < L+w := by
    by_contra! hh
    rw [show L+w=1 by omega,mul_one,← OMA.A211384.prime_increment p hp3 hp,← sq] at ha
    exact h₀.ne ha.symm
  obtain ⟨r,hr⟩ := logarithmic hp hp3 ha h₁
  exact ⟨L+w,r,hh,ha,hr⟩

end A211384LowMass
