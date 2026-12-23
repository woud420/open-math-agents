import A211384Track22RecoverMinimal
import A211384Track22InterpShiftTwentyNine

/-!
# A single binary recovery would require concurrent losses at two adjacent steps
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem Miss.dual (h : Miss n 2 x w b) (ha : Prior n)
    (hi : x.Prime) (hr : 2*r+1 = x) (hp : (r+1).Prime) (hx : 73 ≤ x)
    (hn : x+2 < n) (hk : 3*k=x-1) :
    ∃ t, 0 < t ∧ Q 2 r = t*a (r+1)+3 ∧ Q 2 (r+1) = t*a r+3 ∧
      Q 3 (k+1) < Q 3 k ∧ 4+a (k+1) ≤ Q 3 k*(a (k+1)-a k) ∧
      a (k+1) ∣ Q 3 k*(a (k+1)-a k)-4 := by
  obtain ⟨hl,ht,_⟩ := h.prime_position hi hr hp (by omega)
  have h₂ : a (2*(r+1)) = a (2*r)+3 := by
    rwa [show 2*(r+1)=x+1 by omega, show 2*r=x-1 by omega]
  have h₃ : a (3*(k+1)) = a (3*k)+4 := by
    rw [show 3*(k+1)=x+2 by omega,hk]
    omega
  have hw := h.prime_first (by omega) hi
  have hm := (odd_prime_binary hp (by omega)).1
  have hg := pitch (by decide : 1 < 2) (by omega : 0 < r+1)
  rw [hm] at hg
  have hv := Nat.mul_le_mul_left b (covers_one (show x < 2*(r+1) by omega)
    (show 2*(r+1) ≤ x+w by omega) modulus)
  rw [←hg] at hv
  have hh : 3 < Q 2 (r+1) := by
    have he := h.level
    have hs := h.small
    by_cases hb : b=0
    · have hu := h.exact
      have hv := lt_index (by decide : 1 < 2) (by omega : 0 < x+w)
      have hy := strict_index hv
      have hz := quot 2 (x+w)
      rw [hu,hb,Nat.zero_add,Nat.one_mul] at hz
      omega
    apply Nat.lt_of_mul_lt_mul_right (a:=a (r+1))
    rw [quot]
    exact (Nat.le_mul_of_pos_left _ (show 0 < b by omega)).trans_lt
      ((hv.trans_lt hs).trans_le (term_mono (by omega)))
  obtain ⟨t,hu,hq,hv'⟩ := quotient_gap_prime h₂ hh hp (by omega)
  have ho := ha.shift_twentyNine (by omega : 24 ≤ k+1) (by omega)
  exact ⟨t,hu,hq,hv',quotient_bend h₃ (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.dual
