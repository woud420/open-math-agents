import A211384Track22FiniteSpanWindowFiveCube

/-!
# Pricing the first three remaining odd-prime deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l l' : List Nat}

theorem SpanOddSet.up (hl : SpanOddSet p v l) (hh : 2<p) (hv : 0<v)
    (hd : d∈l) : p*d≤p*v-1 := by
  obtain ⟨r,_,hr,he,_⟩ := hl.entry hh hv hd
  have := Nat.mul_le_mul_right d (by omega : 3≤r)
  have := Nat.mul_lt_mul_of_pos_left (by omega : d<v) (by omega : 0<p)
  omega

theorem Prior.span_window_five_odd (h : Prior n) (hn : p*v≤n)
    (hp : IsPrime p) (hh : 2<p) (hv : 2≤v) (hl : SpanOddSet p v l')
    (hm : l.length≤3) (hw : l⊆l') (ho : l.Pairwise (· > ·))
    (hu : u≤2*v) (hu' : ∀ i∈l, u≤ i) :
    fee p l*a u*3≤a (p*v-1)^2 := by
  have h₀ := Nat.mul_le_mul_right v (by omega : 3≤p)
  have h₁ := Nat.le_trans (by decide : 3≤a 2) (term_mono (by omega : 2≤p*v-1))
  cases l with
  | nil =>
    rw [fee_nil,Nat.one_mul,Nat.pow_two]
    exact Nat.mul_le_mul (term_mono (by omega)) h₁
  | cons i l =>
    obtain ⟨r,fr,hr,er,hi⟩ := hl.entry hh (by omega) (hw (.head _))
    have h₂ := term_mono (hl.up hh (by omega) (hw (.head _)))
    have h₃ := Nat.le_trans (by decide : 3≤a 2) (term_mono hi)
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one,Nat.pow_two]
      apply Nat.mul_le_mul _ h₁
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (hu' i (.head _))))
        (by rw [quot];exact h₂)
    | cons j l =>
      obtain ⟨s,fs,_,es,hj⟩ := hl.entry hh (by omega) (hw (.tail _ (.head _)))
      have h₄ := (List.pairwise_cons.mp ho).1 j (.head _)
      have hs := span_remove_lt (by omega) er es h₄
      cases l with
      | nil =>
        have h₅ := Nat.mul_le_mul_left (Q p i) h₃
        have h₆ := Nat.mul_le_mul_left (Q p j) (term_mono (hu' j (.tail _ (.head _))))
        have h₇ := term_mono (hl.up hh (by omega) (hw (.tail _ (.head _))))
        rw [quot] at h₅ h₆
        rw [fee_cons,fee_cons,fee_nil,Nat.mul_one,Nat.pow_two]
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
          (Nat.mul_le_mul (Nat.le_trans h₅ h₂) (Nat.le_trans h₆ h₇))
      | cons k l =>
        obtain ⟨t,ft,_,et,_⟩ := hl.entry hh (by omega) (hw (.tail _ (.tail _ (.head _))))
        have h₅ := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 k (.head _)
        have ht := span_remove_lt (by omega) es et h₅
        have h₆ := h.span_window_odd_triple hn (by omega) hp hh fr.prime fs.prime ft.prime
          hr hs ht er es et h₅ h₄
        have h₇ := Nat.mul_le_mul_left (Q p j)
          (Nat.le_trans (by decide : 3≤a 2) (term_mono hj))
        have h₈ := Nat.mul_le_mul_left (Q p k) (term_mono (hu' k (.tail _ (.tail _ (.head _)))))
        rw [quot] at h₇ h₈
        have h₉ : l=[] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hm;omega)
        rw [h₉,fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one]
        rw [←quot p i] at h₆
        apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i))
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left (Q p i*a i) h₇) h₈) h₆)

end A211384Rounding
#print axioms A211384Rounding.SpanOddSet.up
#print axioms A211384Rounding.Prior.span_window_five_odd
