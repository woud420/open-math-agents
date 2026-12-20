import A211384Track22FiniteSpanGroupOddPair

/-!
# Uniform price of the initial group using two consecutive resets
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l w' : List Nat}

theorem Prior.span_odd_front (h : Prior n) (hp : p=3 ∨ p=5 ∨ p=7)
    (hv : 100≤v) (hn : p*v≤n) (hl : SpanOddSet p v w')
    (hm : l.length≤2) (hs : l ⊆ w') (ho : l.Pairwise (· > ·))
    (hu : u≤2*v) (hw : ∀ i∈l, u≤ i) :
    fee p l*a u*3≤a (p*v-1)*a (v/2) := by
  have h₀ := Nat.mul_le_mul_right v (by omega : 3≤p)
  have h₁ := Nat.le_trans (by decide : 3≤a 2) (term_mono (by omega : 2≤v/2))
  cases l with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact Nat.mul_le_mul (term_mono (by omega)) h₁
  | cons i l =>
    obtain ⟨r,fr,hr,er,hi⟩ := hl.entry (by omega) (by omega) (hs (.head _))
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one]
      have h₂ := Nat.mul_le_mul_right i (by omega : 3≤r)
      have h₃ := Nat.mul_lt_mul_of_pos_left (by omega : i<v) (by omega : 0<p)
      apply Nat.mul_le_mul _ h₁
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (hw i (.head _))))
        (by rw [quot];exact term_mono (by omega))
    | cons j l =>
      obtain ⟨s,fs,_,es,_⟩ := hl.entry (by omega) (by omega) (hs (.tail _ (.head _)))
      have h₂ := (List.pairwise_cons.mp ho).1 j (.head _)
      have h₃ := h.span_odd_pair hp hv hn fr.prime fs.prime hr
        (span_remove_lt (by omega) er es h₂) er es
      have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left (Q p i) (Nat.le_trans (by decide : 3≤a 2)
        (term_mono hi))) (Nat.mul_le_mul_left (Q p j) (term_mono (hw j (.tail _ (.head _)))))
      rw [quot,quot] at h₄
      have h₅ : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hm;omega)
      rw [h₅,fee_cons,fee_cons,fee_nil,Nat.mul_one]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₄ h₃)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_odd_front
