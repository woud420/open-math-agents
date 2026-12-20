import A211384Track22FiniteTieRows
import A211384Track22FiniteTieWindow

/-!
# Descent under a bound on the number of earlier doubling losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.earlier_tie_rows (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q)
    (ht : ¬2∣t) (hk : 0<k) (hr : z=t*2^k)
    (hl : (tieLosses q z k).card<t.properDivisors.card) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨_,hi,hu,_⟩ := h.tie_remainder hz (by omega) hs hf he hq hm
  have hv := Nat.le_trans (Nat.le_mul_of_pos_right _ hi) hu
  obtain ⟨_,_,_,_,hh,_⟩ := (h.crossing (by omega)).exact_half (by omega) hs hf (by omega) he
  exact Nat.not_le_of_lt hl (h.tie_rows hw hq hh hv ht hk hr)

theorem Peak.earlier_tie_budget (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q)
    (ht : ¬2∣t) (hk : 0<k) (hr : z=t*2^k)
    (hl : ∀ j, j<k → Q 2 (q*z)+k*(Q 2 (2^j*(t*q))-Q 2 (2*(2^j*(t*q))))<Q 2 q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨_,hi,hu,_⟩ := h.tie_remainder hz (by omega) hs hf he hq hm
  have hv := Nat.le_trans (Nat.le_mul_of_pos_right _ hi) hu
  obtain ⟨_,_,_,_,hh,_⟩ := (h.crossing (by omega)).exact_half (by omega) hs hf (by omega) he
  have hp := Nat.pos_of_mul_pos_right (by omega : 0<t*2^k)
  obtain ⟨j,hj,_,ha⟩ := h.tie_row hw hq hh hv (by decide : 0<1) hp (by decide)
    ht hk (by rw [Nat.one_mul,Nat.mul_comm];exact hr)
  rw [if_pos rfl] at ha
  have := hl j hj
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_tie_rows
#print axioms A211384Rounding.Peak.earlier_tie_budget
