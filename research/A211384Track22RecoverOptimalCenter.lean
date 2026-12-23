import A211384Track22RecoverOptimalBase

/-!
# The central jump costs the next even step multiplied by the preceding even term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.twin_price (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) :
    3 ∣ a (x+3)-a (x+1) ∧
    (a (x+3)-a (x+1)-1)*a (x-1) ≤ a (x+1)+1 ∧
    multiplier (z+1) ≤ 2 := by
  have hz := h.after_two
  have hx := h.left
  obtain ⟨he,_,ha,_⟩ := prime_odd_step hp (by omega)
  obtain ⟨hf,_,hb,_⟩ := prime_odd_step hq (by omega)
  rw [show x+2-1=x+1 by omega] at hf
  have hh := h.narrow_ratio (by have := h.twin_band hp hq;omega) (by omega) he
  have hv := h.twin_growth hp hq
  refine ⟨Nat.dvd_sub hb ha,?_,multiplier_less (by omega) ?_⟩
  · rw [hf] at hh
    rwa [Nat.sub_sub]
  rw [Nat.add_sub_cancel];omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_price
