import A211384Track22FiniteEndThirdShort

/-!
# An earlier small multiplier near one of the two semiprimes
-/
namespace A211384Rounding

variable {q z r s t x y b c v n : Nat}

def EndInterval (r t b : Nat) :=
  ∃ i, r*(t-1) < i ∧ i<r*t ∧ (b+1)*a (i-1)<b*a i ∧ ¬IsPrime i ∧ multiplier i≤b

theorem end_slow (hr : 1<r) (ht : 3≤t) (hb : 0<b) (hv : b+1≤r*(t-1))
    (he : ¬EndInterval r t b) :
    b^(r-1)*a (r*t-1)≤(b+1)^(r-1)*a (r*(t-1)) := by
  have ht' : r*(t-1)+(r-1)=r*t-1 := by
    have hh := Nat.le_mul_of_pos_right r (by omega : 0<t)
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  apply Nat.le_of_not_lt
  intro hh
  rw [←ht'] at hh
  obtain ⟨i,h₁,h₂,h₃⟩ := shift_one (by omega) hb hh
  exact he ⟨i,h₁,by omega,h₃⟩

theorem end_interval (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hi : r<s) (hl : 3≤t) (hn : r*(s*t)<n)
    (hh : 2*a (r*(s*t)-1)<a (r*(s*t))) (hm : multiplier (r*s)=1)
    (hb : 0<b) (hv : 0<v) (hw : b+1≤r*(t-1)) (hc : (v+1)*a s≤Q 2 t)
    (ha : (v+1)^2*(b+1)^(r-1+(s-1))≤v^2*(2*b^(r-1+(s-1)))) :
    EndInterval r t b ∨ EndInterval s t b := by
  apply Classical.byContradiction
  intro he
  have h₁ := end_slow hr.large hl hb hw (fun hd => he (.inl hd))
  have h₂ := end_slow hs.large hl hb
    (Nat.le_trans hw (Nat.mul_le_mul_right _ (Nat.le_of_lt hi))) (fun hd => he (.inr hd))
  have h₃ := end_semi_margin hr ht (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono (Nat.le_of_lt hi))) hc)
  have h₄ := end_semi_margin hs ht hc
  have h₅ := Nat.mul_le_mul h₁ h₂
  have h₆ := Nat.mul_le_mul h₃ h₄
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm ((b+1)^_),←Nat.pow_add,←Nat.pow_add] at h₅
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (v+1),←Nat.pow_two,←Nat.pow_two] at h₆
  have h₇ := Nat.mul_le_mul_left (b^(r-1+(s-1))) h₆
  rw [Nat.mul_left_comm _ ((v+1)^2)] at h₇
  have h₈ := Nat.le_trans h₇ (Nat.mul_le_mul_left _ h₅)
  rw [←Nat.mul_assoc ((v+1)^2)] at h₈
  have h₉ := Nat.le_trans h₈ (Nat.mul_le_mul_right _ ha)
  rw [Nat.mul_left_comm _ (v^2),Nat.mul_assoc (v^2) (2*_),
    Nat.mul_assoc 2,Nat.mul_left_comm 2] at h₉
  exact Nat.not_lt_of_ge
    (Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h₉ (Nat.pow_pos hv)) (Nat.pow_pos hb))
    (end_short_rise h hr hs ht (by omega) hl hn hh hm)

theorem end_tiny_interval (h : Prior n) (hs : IsPrime s) (ht : IsPrime t)
    (hi : s=3 ∨ s=5 ∨ s=7) (hl : s+2≤t) (hn : 2*(s*t)<n)
    (hh : 2*a (2*(s*t)-1)<a (2*(s*t))) (hc : 11*a s≤Q 2 t) :
    EndInterval 2 t (2*s) ∨ EndInterval s t (2*s) := by
  apply end_interval h twoPrime hs ht (by omega) (by omega) hn hh _ (by omega)
    (by decide : 0<10) (by omega) hc
  · rcases hi with rfl|rfl|rfl <;> decide
  rcases hi with rfl|rfl|rfl <;> decide +kernel

end A211384Rounding
#print axioms A211384Rounding.end_slow
#print axioms A211384Rounding.end_interval
#print axioms A211384Rounding.end_tiny_interval
