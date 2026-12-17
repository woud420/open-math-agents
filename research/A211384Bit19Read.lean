import A211384Bit19Span

/-!
# Reading a packed sum without carry across counters
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

variable {L : List Row} {n k i j : ℕ}

theorem vec_read (h : clean L) (hl : bias L+totalCap L<base) (hi : i<k) (hj : j<17) :
    read base (vec n k L) (17*i+j) = pick (pack (n+i) L) j := by
  induction L generalizing i j with
  | nil => simp [pick,vec,pack,read_div]
  | cons r L ih =>
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
    have hr : clean [r] := by simp [clean,h.1]
    rw [bias,totalCap] at hl
    have h₀ {i j : ℕ} (ha : i<k) (hb : j<17) := ih h.2 (by omega) ha hb
    have h₁ (i j : ℕ) (hi : i<k) (hj : j<17) :
        read base (span r n k k) (17*i+j) = pick (r.item (n+i)) j := by
      rw [←via_words _ _ _ hj,span_read h.1 hi le_rfl]
    have h₂ (i j : ℕ) (hj : j<17) :
        pick (r.item (n+i)) j + pick (pack (n+i) L) j < base := by
      have hb : bias [r] + totalCap [r]<base := by simp only [bias,totalCap];omega
      have hx := pack_read hr hb (n+i) j hj
      simp only [pack,add_zero,bias,totalCap] at hx
      have hy := pack_read h.2 (by omega) (n+i) j hj
      omega
    have h₃ (a : ℕ) (ha : a<17*k) :
        read base (span r n k k) a + read base (vec n k L) a < base := by
      have hi' : a/17<k := by omega
      have hj' : a%17<17 := by omega
      have e := h₁ _ _ hi' hj'
      have e' := h₀ hi' hj'
      rw [Nat.div_add_mod] at e e'
      rw [e,e']
      exact h₂ _ _ hj'
    rw [vec,read_add h₃ _ (by omega),h₁ _ _ hi hj,h₀ hi hj,pack,pick_add (h₂ i) _ hj]

end A211384Bit19
#print axioms A211384Bit19.vec_read
