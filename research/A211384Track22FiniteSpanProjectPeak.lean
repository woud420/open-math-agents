import A211384Track22FiniteSpanProjectTriple
import A211384Track22OriginForce

/-!
# The binary quotient cannot be the one making the large preceding drop
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem SpanCeiling.cube (hc : SpanCeiling (3*v) 2)
    (hf : SpanFriend (3*v) p r) (hp : r<p) (hv : 100≤v)
    (h : Prior n) (hn : 3*v≤n) (ha : a (3*v)=modulus (3*v))
    (hb : a (2*(3*v))=modulus (2*(3*v))) :
    8*a (2*(3*v))≤a (3*v-1)^3 := by
  have he : SpanAbove (3*v) 3 := fun _ _ hh=>hh
  obtain ⟨l,ho,hl⟩ := span_odd_set (by decide : 2<3) (by omega : 0<v) he
  have h₂ := hl.chain_fee hv hc hf hp ho h hn
  have h₃ := q_pos (by omega : 0<3) (by omega : 0<v/2)
  have h₄ := Nat.le_of_dvd (Nat.mul_pos h₃ (Nat.mul_pos (positive (by omega : 0<2*v))
    (fee_pos (by omega) (by omega : 0<2*v) (by
      intro i hi
      obtain ⟨r,hr,hh,he⟩ := (hl i).mp hi
      exact ⟨r,hr,by omega,he⟩)))) (hl.consecutive threePrime (by omega) (by omega) he ha hb)
  have h₅ := Nat.mul_lt_mul_of_pos_left (by omega : v/2<v) (by omega : 0<3)
  have h₆ := Nat.mul_le_mul (term_mono (by omega : 2*v≤3*v-1))
    (Nat.mul_le_mul (term_mono (by omega : 3*(v/2)≤3*v-1)) h₂)
  rw [←quot 3 (v/2)] at h₆
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v/2))
  rw [Nat.pow_succ',Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 8≤a 2*3) h₄))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))))

theorem Peak.span_project_binary (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hq : 8*z≤q) : 6*Q 2 (z-1)≤Q 2 z*a (z-1) := by
  by_contra! hd
  have h₁ : SpanDrop q z (a (z-1)) := ⟨h,hz,by omega,hd⟩
  have h₂ := h.high_slot (by omega) hs hf hh
  have h₃ := h₂.1
  have h₄ := h₂.2.1
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₅ := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
  have h₆ : a (z-1)<2*(Q 2 z+1) := by omega
  have h₇ := h₁.ceiling hq h₄ hb
  obtain ⟨l,hl⟩ := span_project_sheet hz h₄
  obtain ⟨r,p,hr,hp⟩ := hl.close hz hb h₆
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  obtain ⟨v,rfl⟩ := h₁.third hq h₄ hb h₆
  exact Nat.not_lt_of_ge (h₇.cube hr.symm hp (by omega) h.before hn ha hb)
    (h.binary_odd_high (by omega) hs hf hh).2

theorem Peak.span_project_other (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hq : 8*z≤q) : Q q z*a (z-1)<6*Q q (z-1) :=
  (h.drop_high hz hs hf hh).resolve_left
    (Nat.not_lt_of_ge (h.span_project_binary hz hs hf hh hq))

end A211384Rounding
#print axioms A211384Rounding.SpanCeiling.cube
#print axioms A211384Rounding.Peak.span_project_binary
#print axioms A211384Rounding.Peak.span_project_other
