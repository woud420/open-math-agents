import A211384Track22FiniteReturnSilentCert

/-!
# Only four small odd primes can avoid both binary parity checks
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_silent_primes (hr : Nat.Prime r) (hh : 2<r)
    (h₂ : ¬2∣Q r 2) (h₄ : ¬2∣Q r 4) :
    (r=5 ∨ r=53 ∨ r=61 ∨ r=103 ∨ 167≤r) ∧
    (r<181 → 2∣Q r 3 ∨ 2∣Q r 6) ∧
    (r<172 → 2∣Q r 5 ∨ 2∣Q r 10) ∧
    (r<103 → 2∣Q r 7 ∨ 2∣Q r 14 ∨ r=5) := by
  by_cases hl : r<181
  · have h₀ := of_decide_eq_true
      (List.all_eq_true.mp return_silent_certificate r (List.mem_range.mpr hl)) hr hh
    rw [pscompute_get pack_certificate.1 (by omega),pscompute_get pack_certificate.1 (by omega),
      pscompute_get pack_certificate.1 (by omega),pscompute_get pack_certificate.1 (by omega),
      pscompute_get pack_certificate.1 (by omega),pscompute_get pack_certificate.1 (by omega),
      pscompute_get pack_certificate.1 (by omega),pscompute_get pack_certificate.1 (by omega)] at h₀
    unfold Q at *
    rw [show a 2=3 by decide] at h₂
    rw [show a 4=6 by decide] at h₄
    rw [show a 3=4 by decide,show a 6=12 by decide,show a 5=7 by decide,
      show a 10=21 by decide,show a 7=13 by decide,show a 14=39 by decide]
    obtain ⟨ha,hb,hc,hd⟩ := h₀ (by omega) (by omega)
    have := hb (by omega)
    exact ⟨ha,fun _=>by omega,hc,hd⟩
  omega

end A211384Rounding
#print axioms A211384Rounding.return_silent_primes
