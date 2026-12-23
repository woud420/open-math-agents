import A211384Track22RecoverOptimalLast
import A211384Track22RecoverGatePeak

/-!
# A required return on a fixed interval at any pair of large prime endpoints
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.prime_gate (h : BestTie n z x y) (hp : x.Prime)
    (hq : y.Prime) (hl : x ≤ y) (hx : 3*z ≤ x) (hs : 2*s=y-1)
    (hs' : 25 ≤ s) (he : ¬ Earlier n) :
    Q 2 (s+1) < Q 2 s ∧ Q 2 s < Q 2 (3*s) ∧
    Q 2 s < bothBounds n 2 (s+1) (Q 2 (s+1)) (2*s-1) := by
  have hr : Q 2 (s+1) < Q 2 s ∧ Q 2 s < Q 2 (3*s) := by
    rcases h.prime_upper hp hq hl hx hs with hm|hm
    · exact (h.prime_last hp hq hl hm hs hs').resolve_left he
    exact hm
  have hb := (bothBounds_upper (by decide : 1 < 2) (by omega : 3 ≤ s+1)
    (le_refl (Q 2 (s+1))) he (2*s-1)).1
  rw [show s+1+(2*s-1)=3*s by omega] at hb
  exact ⟨hr.1,hr.2,hr.2.trans_le hb⟩

theorem BestTie.contact_descent (h : BestTie n z x y) (hp : x.Prime)
    (hq : y.Prime) (hl : x ≤ y) (hx : 3*z ≤ x) (hs : 2*s=y-1)
    (hs' : 25 ≤ s)
    (hc : Q 2 s ≤ Q 2 (s+1) ∨ bothBounds n 2 (s+1) (Q 2 (s+1)) (2*s-1) ≤ Q 2 s) :
    Earlier n := by
  by_contra he
  have hv := h.prime_gate hp hq hl hx hs hs' he
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_gate
#print axioms A211384Rounding.LastFall.BestTie.contact_descent
