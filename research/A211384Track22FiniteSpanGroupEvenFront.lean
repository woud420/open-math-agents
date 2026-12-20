import A211384Track22FiniteSpanGroupEvenThree

/-!
# Fitting the leading group below the even base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem Prior.span_group_even_front (h : Prior n) (hn : 2*x≤n)
    (hi : x=p*d) (hp : Factor x p) (hh : 2<p) (ht : 1<d)
    (he : ¬105∣x)
    (hm : l.length≤2) (ho : (d::l).Pairwise (· > ·)) (hs : SpanFourSet x x l)
    (hu : u≤d) (hv : ∀ i∈l, u≤ i) (hl : ∀ i∈l, 1< i) :
    Q 2 d*(fee 2 l*a u)≤a (2*x-1) := by
  have h₀ := Nat.mul_le_mul_right d (by omega : 3≤p)
  cases l with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hu))
      (by rw [quot];exact term_mono (by omega))
  | cons i l =>
    have h₁ := (List.pairwise_cons.mp ho).1 i (.head _)
    have hi' := hl i (.head _)
    obtain ⟨r,fr,_,er⟩ := hs i (.head _)
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one,←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (hv i (.head _))))
        (h.span_even_double hn (by omega) h₁ hi')
    | cons j l =>
      have h₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 j (.head _)
      obtain ⟨s,fs,_,es⟩ := hs j (.tail _ (.head _))
      have h₃ := hv j (.tail _ (.head _))
      have h₄ : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hm;omega)
      have h₅ := span_remove_lt (by omega) hi er h₁
      have h₆ := span_remove_lt (by omega) er es h₂
      have h₇ : 11≤s := by
        by_contra! h₈
        have := lane_small_prime fr.prime (by omega)
        have := lane_small_prime fs.prime (by omega)
        have := odd_prime_not_even hp.prime (by omega)
        obtain ⟨rfl,rfl,rfl⟩ : p=3 ∧ r=5 ∧ s=7 := by omega
        exact he (hp.triple fr fs h₅ h₆)
      rw [h₄,fee_cons,fee_cons,fee_nil,Nat.mul_one,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₃))
        (h.span_even_front_three hn ht hi' hp.prime fr.prime hh h₅ h₆ hi er es h₂ h₁ h₇)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_group_even_front
