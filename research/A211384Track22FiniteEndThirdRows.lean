import A211384Track22FiniteEndThirdBinary

/-!
# Paying for three doubling quotients on disjoint rows
-/
namespace A211384Rounding

variable {r s t n i j k b c : Nat}

theorem Prior.end_binary_rows (h : Prior n) (hj : 1<j) (hk : 1<k)
    (hb : ¬2∣b) (hc : ¬2∣c) (h₁ : 2*i≤b*j) (h₂ : 2*(b*j)≤c*k)
    (hn : 2*(c*k)<n) :
    Q 2 k*Q 2 j*Q 2 i*a i≤a (2*(c*k)) := by
  have hv := h.row (by decide : 0<2) (by omega : 0<b) hj (.inr hb) (by omega)
  have hu := h.row (by decide : 0<2) (by omega : 0<c) hk (.inr hc) hn
  have ha := tri_disjoint (Nat.le_refl (b*j)) h₂ (Nat.le_refl _)
  have hd := Nat.le_trans (Nat.mul_le_mul_right (a (b*j)) (Nat.mul_le_mul hu hv)) ha
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁)) hd

theorem Prior.end_binary_separated (h : Prior n) (hr : 3≤r) (hs : r<s) (ht : s<t)
    (hn : r*(s*t)<n) (hc : 15≤r ∨ 11≤r ∧ 6*r≤5*s ∨ 7≤r ∧ 2*r≤s ∨ 6*r≤s) :
    Q 2 (s*t)*Q 2 (r*t)*Q 2 (r*s)*6 ≤ a (r*(s*t)-1) := by
  have h₁ := Nat.mul_lt_mul_of_pos_left ht (by omega : 0<r)
  have h₂ := Nat.mul_lt_mul_of_pos_right hs (by omega : 0<t)
  have h₃ := Nat.mul_le_mul hr (show 4≤s by omega)
  have ha : 6≤a (r*s) := Nat.le_trans (by decide : 6≤a 4) (term_mono (by omega))
  have hh : ∃ c, ¬2∣c ∧ 2*(3*(r*t))≤c*(s*t) ∧ 2*c<r := by
    rcases hc with hc|⟨hc,hg⟩|⟨hc,hg⟩|hc
    · exact ⟨7,by decide,by omega,by omega⟩
    · have hd := Nat.mul_le_mul_right t hg
      rw [Nat.mul_assoc,Nat.mul_assoc 5] at hd
      exact ⟨5,by decide,by omega,by omega⟩
    · have hd := Nat.mul_le_mul_right t hg
      rw [Nat.mul_assoc] at hd
      exact ⟨3,by decide,by omega,by omega⟩
    have hd := Nat.mul_le_mul_right t hc
    rw [Nat.mul_assoc] at hd
    exact ⟨1,by decide,by omega,by omega⟩
  obtain ⟨c,hc,hd,he⟩ := hh
  have hf := Nat.mul_lt_mul_of_pos_right he (by omega : 0<s*t)
  rw [Nat.mul_assoc] at hf
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha)
    (Nat.le_trans (h.end_binary_rows (by omega : 1<r*t)
      (by omega : 1<s*t) (by decide : ¬2∣3) hc (by omega) hd (by omega))
      (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.end_binary_rows
#print axioms A211384Rounding.Prior.end_binary_separated
