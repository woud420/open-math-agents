import A211384Track22FiniteSpanWindowFivePrice

/-!
# A cubic bound for the leading group at even indices
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem Prior.span_window_five_even (h : Prior n) (hn : 2*x≤n)
    (hi : x=p*d) (hp : Factor x p) (hh : 2<p) (ht : 1<d)
    (he : ¬SpanFirstFour x)
    (hm : l.length≤3) (ho : (d::l).Pairwise (· > ·)) (hs : SpanFourSet x x l)
    (hu : 1<u) (hu' : u≤d) (hv : ∀ i∈l, u≤ i) :
    (3*a x*Q 4 d)*(fee 4 l*a u)≤a (2*x-1)^3 := by
  have h₀ := Nat.mul_le_mul_right d (by omega : 3≤p)
  have hx : 0<x := by omega
  cases l with
  | nil =>
    have h₁ := Nat.le_trans (by decide : 3≤a 2) (term_mono (by omega : 2≤2*x-1))
    have h₂ := Nat.mul_le_mul_left (Q 4 d) (term_mono hu')
    rw [quot] at h₂
    rw [fee_nil,Nat.one_mul,Nat.mul_assoc (3*a x),Nat.pow_succ,Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul h₁ (term_mono (by omega)))
      (Nat.le_trans h₂ (term_mono (by omega)))
  | cons i l =>
    have h₁ := (List.pairwise_cons.mp ho).1 i (.head _)
    have hi' := hv i (.head _)
    obtain ⟨r,fr,_,er⟩ := hs i (.head _)
    have hr := span_remove_lt hx hi er h₁
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one]
      exact span_window_two_price ht hi' (by omega) h₁
    | cons j l =>
      have h₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 j (.head _)
      obtain ⟨s,fs,_,es⟩ := hs j (.tail _ (.head _))
      have hj' := hv j (.tail _ (.head _))
      have hs' := span_remove_lt hx er es h₂
      have h₃ := span_window_five_aux hx hi es fs.prime (by omega) (by omega) (by omega)
      have h₄ := span_window_five_aux hx er es fs.prime (by omega) hs' (by omega)
      cases l with
      | nil =>
        rw [fee_cons,fee_cons,fee_nil,Nat.mul_one]
        exact span_window_three_price (by omega) (by omega) hj' hx
          (h.span_window_three_move hn hi er es hp.prime fr.prime fs.prime hh hr hs'
            h₃ h₄ (by omega))
      | cons k l =>
        have h₅ := (List.pairwise_cons.mp (List.pairwise_cons.mp
          (List.pairwise_cons.mp ho).2).2).1 k (.head _)
        obtain ⟨t,ft,_,et⟩ := hs k (.tail _ (.tail _ (.head _)))
        have hk' := hv k (.tail _ (.tail _ (.head _)))
        have ht' := span_remove_lt hx es et h₅
        have h₆ : l=[] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hm;omega)
        rw [h₆,fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one]
        exact span_window_four_price (by omega) (by omega) (by omega) hk'
          (h.span_window_four_move hn hi er es et hp.prime fr.prime fs.prime ft.prime hh hr
            hs' ht' h₃ h₄ (by omega) (by omega) he)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_window_five_even
