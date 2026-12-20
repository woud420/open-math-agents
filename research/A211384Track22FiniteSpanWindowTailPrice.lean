import A211384Track22FiniteSpanWindowTailSplit

/-!
# A quotient and any number of sparse extra factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem span_charge_head (l t : List Nat) :
    spanCharge p l≤spanCharge p (l++t) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons d l ih =>
    rw [List.cons_append,spanCharge,spanCharge]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p ih) _

theorem Prior.span_tail_price (h : Prior n) (hn : y<n)
    (ho : l.Pairwise (· > ·)) (hs : SpanFiveSkip (58^4) l)
    (hr : SpanTailRoom p k y l) (hk : 15≤k) (hp : 0<p) (hi : p*k≤y) :
    48*fee 3 l*Q p k≤a y := by
  have hu : 48≤a 15 := by decide
  have hv := Nat.le_mul_of_pos_left k hp
  suffices ∀ m, l.length≤m → 48*fee 3 l*Q p k≤a y from this l.length (Nat.le_refl _)
  intro m
  induction m generalizing l y with
  | zero =>
    intro hm
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
    rw [fee_nil,Nat.mul_one,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hu (term_mono hk))) (by
      rw [quot];exact term_mono hi)
  | succ m ih =>
    intro hm
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one,Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hu (term_mono hk))) (by
        rw [quot];exact term_mono hi)
    | cons d l =>
      obtain ⟨hd,hd',_⟩ := hr d (.head _)
      have he := span_tail_charge hs ho
      have hl : ∀ i∈d::l, 1< i := by intro i h';have := (hr i h').1;omega
      by_cases hf : 123*d≤k
      · have hw := h.span_charge_base threePrime (by decide) hl (by omega : 1<k)
          (by omega) (by omega) (by decide : 1<15) hk (fun _ h' => (hr _ h').1)
        rw [Nat.mul_comm 48,Nat.mul_comm _ (Q ..)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ hu) hw))
          (by rw [quot];exact term_mono hi)
      obtain ⟨front,tail,hf',ha,hb,ht,hs'⟩ := hs.division ho
      have ha' : front ⊆ d::l := by rw [hf'];exact List.subset_append_left ..
      have hb' : tail ⊆ d::l := by rw [hf'];exact List.subset_append_right ..
      have h₁ := hr.lower (by omega)
      have h₂ := hr.shrink ht hb'
      have h₃ : tail.Pairwise (· > ·) := by rw [hf'] at ho;exact (List.pairwise_append.mp ho).2.1
      have h₄ := ih (by omega) h₃ hs' h₂ h₁ (by rw [hf',List.length_append] at hm;omega)
      have h₅ := span_charge_head (p:=3) front tail
      rw [← hf'] at h₅
      have h₆ := Nat.mul_le_mul_right (y/84) (Nat.pow_le_pow_right (by decide : 0<3) hb)
      have h₇ := h.span_tail_apply (fun _ h' => hl _ (ha' h')) (by omega : 1<y/84)
        hn (by omega)
      rw [hf',span_fee_append]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left _ h₄) h₇)

end A211384Rounding
#print axioms A211384Rounding.span_charge_head
#print axioms A211384Rounding.Prior.span_tail_price
