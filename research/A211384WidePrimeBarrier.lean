import A211384WidePrimePeaks

/-!
# An earlier-term test without a power assumption

A large simple-prime contribution at d implies a small rounding
modulus compared with a(d−1). Both quantities can be tested using
only terms strictly before d. The upper endpoint in the bound is
replaced by a(p(p−1)), so every term in the test precedes p²−1
once the final index itself has been discarded.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2100000

def weakIndices (p R L : ℕ) :=
  (Ico (p*R+1) (p^2-1)).filter fun d =>
    p*(p-1)≤d*((p^2-1)/d) ∧
    a (p*(p-1)) < round d ^ (4*L)

theorem first_le {d n R : ℕ} (hd : d∈n.divisors) (hd' : 3≤d) :
    firstMass n R d ≤ round d := by
  have h₀ : 0<round d := Nat.succ_pos _
  apply Nat.le_of_dvd h₀
  apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  obtain ⟨hp,h₁,_⟩ := credited_facts hd hd' hr
  exact Nat.mem_primeFactors.mpr ⟨hp,h₁,h₀.ne'⟩

theorem weak_card {p R L : ℕ} {S : Finset ℕ} (hp : 3≤p) (hR : 1<R)
    (hS : S⊆targets p)
    (h : ∀ n∈S, ∃ d∈n.divisors, p*R<d ∧ a (p^2)<firstMass n (p*R) d^(4*L)) :
    #S≤#(weakIndices p R L)+1 := by
  let f := fun d => d*((p^2-1)/d)
  have h₀ : S⊆insert (p^2-1) ((weakIndices p R L).image f) := by
    intro n hn
    by_cases H : n=p^2-1
    · exact mem_insert.mpr (.inl H)
    obtain ⟨hl,hu,_⟩ := target_prime (by omega) (hS hn)
    obtain ⟨d,hd,hd',h₁⟩ := h n hn
    have h₂ := (Nat.mem_divisors.mp hd).1
    have h₃ := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) h₂
    have h₄ := Nat.le_mul_of_pos_right p (by omega : 0<R)
    have h₅ : f d=n := by
      obtain ⟨t,rfl⟩ := h₂
      unfold f
      rw [target_index (by omega) hl hu]
    apply mem_insert.mpr
    right
    refine mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩,h₅⟩
    · exact hl.trans_eq h₅.symm
    have h₆ := increasing (hl.trans_lt hu)
    have h₇ := first_le (R:=p*R) hd (by omega)
    exact (h₆.trans h₁).trans_le (Nat.pow_le_pow_left h₇ _)
  exact (card_le_card h₀).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))

theorem barrier (ε : ℝ) (hε : 0<ε) :
    ∃ J : ℕ, 0<J ∧ ∀ᶠ p : ℕ in atTop,
      ∀ R L : ℕ, 1<R → R^J≤p → 4+2*Real.log p≤ε*L →
        (#(weakIndices p R L):ℝ)+1 < (1/2-ε)*p → ¬concentrated p := by
  obtain ⟨J,hJ,h⟩ := concentrated_peaks ε hε
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop 3,h] with p hp h R L hR hR' hL hs hc
  obtain ⟨S,hS,h₀,h₁⟩ := h hc R L hR hR' hL
  have h₂ := weak_card hp hR hS h₁
  exact hs.not_ge (h₀.trans (by exact_mod_cast h₂))

#print axioms barrier
end A211384Wide
