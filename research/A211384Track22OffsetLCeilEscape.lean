import A211384Track22OffsetLCeilTail
import Mathlib.NumberTheory.Bertrand

/-!
# An explicit tripling record without any asymptotic hypothesis
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- If the previous record has value r by index z, a strictly larger
tripling quotient occurs by this index, provided all earlier rows are ordered. -/
def recordLimit (r z : Nat) := 576*(2*(2*(r*r+1)*z)+1+z)^5

theorem recordLimit_mono (hr : r≤k) (hz : z≤t) : recordLimit r z≤recordLimit k t := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.mul_le_mul hr hr) 1)) hz
  exact Nat.mul_le_mul_left 576 (Nat.pow_le_pow_left (by omega) _)

theorem recordLimit_ge (r z : Nat) : z≤recordLimit r z := by
  have hi := Nat.pow_le_pow_right (by omega : 0<2*(2*(r*r+1)*z)+1+z) (by decide : 1≤5)
  rw [Nat.pow_one] at hi
  unfold recordLimit
  omega

theorem TripleCap.escape (h : TripleCap r w) (hn : Prior n) (hz : 1<z)
    (hr : Q 3 z=r) (hw : recordLimit r z≤w) (hl : w<n) : False := by
  have hv := Nat.le_mul_of_pos_left z (by omega : 0<2*(r*r+1))
  obtain ⟨p,hp,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (2*(r*r+1)*z) (by omega)
  obtain ⟨hp',hf⟩ := Nat.prime_def.mp hp
  exact h.bend hn hz hr (p:=p) ⟨hp',hf⟩ ha (by omega) hw hl

def recordBox : Nat → Nat
  | 0 => 2
  | r+1 => recordLimit (r+1) (recordBox r)

theorem recordBox_ge (r : Nat) : 2≤recordBox r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => exact Nat.le_trans ih (recordLimit_ge _ _)

theorem TripleCap.impossible (h : TripleCap r w) (hn : Prior n)
    (hw : recordBox r≤w) (hl : w<n) : False := by
  induction r generalizing w with
  | zero =>
    have hh := h 2 (by decide) hw
    have := q_pos (by decide : 0<3) (by decide : 0<2)
    omega
  | succ r ih =>
    rw [recordBox] at hw
    have hm := Nat.le_trans (recordLimit_ge _ _) hw
    refine ih (w:=recordBox r) ?_ (Nat.le_refl _) (Nat.lt_of_le_of_lt hm hl)
    intro z hz hu
    have ha := h z hz (Nat.le_trans hu hm)
    by_cases he : Q 3 z=r+1
    · exact False.elim (h.escape hn hz he
        (Nat.le_trans (recordLimit_mono (Nat.le_refl _) hu) hw) hl)
    omega

theorem Prior.offset_record (h : Prior n) (hl : recordBox r<n) :
    ∃ d, 1<d ∧ d≤recordBox r ∧ r<Q 3 d := by
  apply Classical.byContradiction
  intro hh
  have hu : TripleCap r (recordBox r) := by
    intro d hd ht
    exact Nat.le_of_not_lt fun hs => hh ⟨d,hd,ht,hs⟩
  exact hu.impossible h (Nat.le_refl _) hl

end A211384Rounding
#print axioms A211384Rounding.recordLimit_mono
#print axioms A211384Rounding.recordLimit_ge
#print axioms A211384Rounding.TripleCap.escape
#print axioms A211384Rounding.recordBox_ge
#print axioms A211384Rounding.TripleCap.impossible
#print axioms A211384Rounding.Prior.offset_record
