import A211384Track22RecoverOptimalDrop

/-!
# Recovery of the full half quotient before the first contact
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.twin_recover (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hs : 2*s=x+1) :
    6*s < n ∧ Q 2 (s+1) < Q 2 s ∧ Q 2 s < Q 2 (3*s) ∧
      Q 2 (3*s)*a (3*s)*a z < a x*a (x+2) := by
  have hz := h.after_two
  have hh := h.twin_band hp hq
  have ht := h.floor
  have hv := (h.twin_product hq).1
  have hl : (6*s+1)*z < (n+1)*z := by
    rw [←hv,←hs,sq,Nat.add_mul,Nat.one_mul]
    have hn := Nat.mul_le_mul_left (2*s) (show 3*z+1 ≤ 2*s by omega)
    nlinarith
  have hi : 6*s < n := by have := Nat.lt_of_mul_lt_mul_right hl;omega
  refine ⟨hi,h.twin_fall hp hq hs,h.lower (by decide : 2 ≤ 2) (by omega) le_rfl (by omega),?_⟩
  rw [quot]
  exact (Nat.mul_lt_mul_of_pos_right (strict_index (by omega))
    (positive (by omega : 0 < z))).trans_le h.contact

theorem BestTie.twin_after (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hs : 2*s=x+1) :
    (Q 2 s-Q 2 (s+1))*a s + (a (x+3)-a (x+1)) =
      Q 2 (s+1)*(a (s+1)-a s) ∧
    (Q 2 s-Q 2 (s+1))*a s+3 ≤ Q 2 (s+1)*modulus (s+1) := by
  have hz := h.after_two
  have hx := h.left
  have hd := h.twin_fall hp hq hs
  have he := Nat.mul_le_mul_right (a s) hd.le
  have hv := increases s
  have hf := Nat.mul_le_mul_left (Q 2 (s+1)) hv.le
  have ha := quot 2 s
  have hb := quot 2 (s+1)
  rw [hs] at ha
  rw [show 2*(s+1)=x+3 by omega] at hb
  have hh := strict_index (show x+1 < x+3 by omega)
  have hl := (h.twin_price hp hq).1
  have h₁ : (Q 2 s-Q 2 (s+1))*a s+(a (x+3)-a (x+1)) =
      Q 2 (s+1)*(a (s+1)-a s) := by rw [Nat.sub_mul,Nat.mul_sub];omega
  have hg := step_le (by omega : 3 ≤ s+1)
  rw [Nat.add_sub_cancel] at hg
  have hi := Nat.mul_le_mul_left (Q 2 (s+1)) (show a (s+1)-a s ≤ modulus (s+1) by omega)
  exact ⟨h₁,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_recover
#print axioms A211384Rounding.LastFall.BestTie.twin_after
