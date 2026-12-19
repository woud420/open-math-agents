import A211384Track22InterpShiftPremium

/-!
# Twentyfold modulus bound for odd semiprimes avoiding three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem shift_twenty_data :
    20*(a 7*a 23)<a 110 ∧ 20*(a 13*a 17)<a 115 ∧
    20*(a 13*a 23)<a 130 ∧ 20*(a 23*a 23)<a 178 := by decide +kernel

theorem shift_prime_range (hp : IsPrime p) (hl : p<29) : p≤23 := by
  have ho : ¬2∣p ∨ p=2 := by
    by_cases he : 2∣p
    · exact .inr ((hp.factors 2 he).resolve_left (by decide)).symm
    exact .inl he
  have h₁ : p≠25 := by
    intro he
    have := hp.factors 5 (by rw [he];decide)
    omega
  have h₂ : p≠27 := by
    intro he
    have := hp.factors 3 (by rw [he];decide)
    omega
  omega

theorem Prior.shift_twenty (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hl : 115≤p*q) (ho : ¬2∣p*q) (ht : ¬3∣p*q) (hn : p*q<n) :
    20*(a p*a q)<a (p*q) := by
  have hh : ∀ r s, IsPrime r → IsPrime s → r≤s → p*q=r*s →
      20*(a r*a s)<a (p*q) := by
    intro r s hr hs hle he
    have h₀ := hr.large
    have h₁ := hs.large
    have h₂ : ¬2∣r := fun hd=>ho (Nat.dvd_trans hd ⟨s,he⟩)
    have h₃ : ¬3∣r := fun hd=>ht (Nat.dvd_trans hd ⟨s,he⟩)
    have h₄ : ¬2∣s := fun hd=>ho (Nat.dvd_trans hd ⟨r,by rwa [Nat.mul_comm s r]⟩)
    have h₅ : ¬3∣s := fun hd=>ht (Nat.dvd_trans hd ⟨r,by rwa [Nat.mul_comm s r]⟩)
    by_cases hu : 30≤r
    · rw [he];exact h.shift_expensive hr hs hu hle (by omega)
    by_cases hu' : 29≤s
    · rw [he];exact h.shift_middle hu' (by omega) (by omega) (by omega)
    have hg := shift_prime_range hs (by omega)
    obtain ⟨ha,hb,hc,hd⟩ := shift_twenty_data
    have hf {i j k : Nat} (f : 20*(a i*a j)<a k) (hv : r≤i) (hw : s≤j) (hx : k≤p*q) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (term_mono hv)
        (term_mono hw))) (Nat.lt_of_lt_of_le f (term_mono hx))
    by_cases hy : r≤7
    · exact hf ha hy hg (by omega)
    by_cases hy' : r≤13
    · by_cases hv : s≤17
      · exact hf hb hy' hv hl
      have := Nat.mul_le_mul (by omega : 11≤r) (by omega : 18≤s)
      exact hf hc hy' hg (by omega)
    have := Nat.mul_le_mul (by omega : 14≤r) (by omega : 14≤s)
    exact hf hd (by omega) hg (by omega)
  rcases Nat.le_total p q with he|he
  · exact hh p q hp hq he rfl
  rw [Nat.mul_comm (a p)]
  exact hh q p hq hp he (Nat.mul_comm ..)

end A211384Rounding
#print axioms A211384Rounding.shift_twenty_data
#print axioms A211384Rounding.shift_prime_range
#print axioms A211384Rounding.Prior.shift_twenty
