import A211384Track22InterpTieScale
import A211384Track22Halving

/-!
# A forced quantitative doubling loss in each odd row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_peak_drop (ht : Q 2 (2^k*x)<Q 2 x) :
    ∃ j, j<k ∧ Q 2 (2*(2^j*x))<Q 2 (2^j*x) ∧
      Q 2 x-Q 2 (2^k*x)≤k*(Q 2 (2^j*x)-Q 2 (2*(2^j*x))) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul] at ht;omega
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at ht ⊢
    by_cases hl : Q 2 (2^k*x)<Q 2 x
    · obtain ⟨j,hj,hh,hu⟩ := ih hl
      by_cases hm : Q 2 (2^j*x)-Q 2 (2*(2^j*x)) < Q 2 (2^k*x)-Q 2 (2*(2^k*x))
      · have := Nat.mul_le_mul_left k (Nat.le_of_lt hm)
        exact ⟨k,by omega,by omega,by rw [Nat.succ_mul k];omega⟩
      exact ⟨j,by omega,hh,by rw [Nat.succ_mul k];omega⟩
    exact ⟨k,by omega,by omega,by rw [Nat.succ_mul k];omega⟩

theorem Peak.tie_row (h : Peak 2 q z) (hw : Widest 2 q z) (hq : z<q)
    (hh : Q 2 z=2*Q 2 (q*z)) (hv : Q 2 z≤Q 2 q)
    (hd : 0<d) (hr : 0<r) (ho : ¬2∣d) (ht : ¬2∣r)
    (hk : 0<k) (hz : z=d*(2^k*r)) :
    ∃ j, j<k ∧ Q 2 (2*(2^j*(r*q)))<Q 2 (2^j*(r*q)) ∧
      Q 2 q-(if d=1 then Q 2 (q*z) else Q 2 z-1)≤
        k*(Q 2 (2^j*(r*q))-Q 2 (2*(2^j*(r*q)))) := by
  have hb := h.base
  have ha := lt_index (Nat.one_lt_two_pow (by omega : k≠0)) hr
  have hu := Nat.le_mul_of_pos_left (2^k*r) hd
  have hn : 2*(r*q)<2*q*z := by
    rw [Nat.mul_comm r,Nat.mul_assoc 2 q z]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by omega)
  have hx := h.before.scale twoPrime (by omega : 1<q) hr (.inr ht) hn
  have hy : Q 2 (2^k*(r*q))≤(if d=1 then Q 2 (q*z) else Q 2 z-1) ∧
      Q 2 (2^k*(r*q))<Q 2 z := by
    rw [←Nat.mul_assoc,Nat.mul_comm _ q]
    split
    · next he =>
        rw [he,Nat.one_mul] at hz
        rw [←hz]
        have := q_pos (by decide : 0<2) (by omega : 0<z)
        omega
    next he =>
      have := h.tie_scale hw hq (by omega : 1<d) ho hz
      omega
  obtain ⟨j,hj,h₁,h₂⟩ := tie_peak_drop (by omega : Q 2 (2^k*(r*q))<Q 2 (r*q))
  exact ⟨j,hj,h₁,Nat.le_trans (by omega) h₂⟩

end A211384Rounding
#print axioms A211384Rounding.tie_peak_drop
#print axioms A211384Rounding.Peak.tie_row
