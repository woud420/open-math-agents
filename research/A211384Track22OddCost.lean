import A211384Track22Flank

/-!
# A bounded tripling quotient on each side of a two-prime jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem product_small (hp : 2≤p) (hx : 0<x)
    (hk : a (2*(p*(q*x)))*a x≤b*b*(a (p*x)*a (q*x))) (hu : p*x≤t) :
    a (3*(q*x)) ≤ b*b*a t*a (q*x) := by
  have hi := Nat.le_mul_of_pos_right (a (2*(p*(q*x)))) (positive hx)
  have hh : 3*(q*x)≤2*(p*(q*x)) := by
    rw [←Nat.mul_assoc 2]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_trans (term_mono hh)
  apply Nat.le_trans hi
  apply Nat.le_trans hk
  rw [Nat.mul_assoc (b*b) (a t)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (term_mono hu))

theorem TripleGrowth.limit_pair (hg : TripleGrowth) (b : Nat) :
    ∃ w, ∀ n x p q, Prior n → 0<x → 2≤p → 1<q → 2*(p*(q*x))<n → flank p q →
      Q 2 x≤b → a (2*(p*(q*x)))*a x≤b*b*(a (p*x)*a (q*x)) → p*(q*x)<w := by
  obtain ⟨u,hu⟩ := hg.index (b*b*b)
  obtain ⟨v,hv⟩ := hg.index (b*b*a u)
  refine ⟨u*v+1,?_⟩
  intro n x p q h hx hp hq hy hf hb hk
  have hi := h.odd_triple hx hy hf hb hk (by omega)
  have h₁ : p*x≤u := Nat.le_of_not_lt fun ht =>
    Nat.not_le_of_lt (hu (p*x) (by omega)) hi
  have hh := product_small hp hx hk h₁
  have h₂ : q*x≤v := Nat.le_of_not_lt fun ht =>
    Nat.not_le_of_lt (hv (q*x) (by omega)) hh
  have h₃ := Nat.le_mul_of_pos_right p hx
  exact Nat.lt_succ_of_le (Nat.mul_le_mul (by omega) h₂)

theorem Prior.delete_odd_pair (h : Prior n) (hx : 0<x) (hp : 0<p) (hq : 0<q)
    (ho : ¬2∣p) (ho' : ¬2∣q) (hy : 2*(p*(q*x))<n) (hb : 3≤b)
    (hc : Q 2 (p*(q*x))≤b) : Q 2 x≤b := by
  by_cases he : x=1
  · rw [he,show Q 2 1=3 by decide]
    exact hb
  have hi := Nat.le_mul_of_pos_left x hq
  have hh := Nat.le_mul_of_pos_left (q*x) hp
  exact Nat.le_trans (h.scale twoPrime (by omega) hq (.inr ho') (by omega))
    (Nat.le_trans (h.scale twoPrime (by omega) hp (.inr ho) hy) hc)

theorem TripleGrowth.odd_pair (hg : TripleGrowth) (hb : 3≤b) :
    ∃ w, ∀ n x p q, Prior n → 0<x → 3≤p → p<q → ¬2∣p → ¬2∣q →
      2*(p*(q*x))<n → Q 2 (p*(q*x))≤b →
      a (2*(p*(q*x)))*a x≤b*b*(a (p*x)*a (q*x)) → p*(q*x)<w := by
  obtain ⟨w,hw⟩ := hg.limit_pair b
  refine ⟨w,?_⟩
  intro n x p q h hx hp hq ho ho' hy hc hk
  have ht := h.delete_odd_pair hx (by omega) (by omega) ho ho' hy hb hc
  rcases odd_flank hp hq ho ho' with hs|hs
  · exact hw n x p q h hx (by omega) (by omega) hy hs ht hk
  rw [Nat.mul_left_comm p q] at hy hk ⊢
  rw [Nat.mul_comm (a (p*x))] at hk
  exact hw n x q p h hx (by omega) (by omega) hy hs ht hk

end A211384Rounding
#print axioms A211384Rounding.product_small
#print axioms A211384Rounding.TripleGrowth.limit_pair
#print axioms A211384Rounding.Prior.delete_odd_pair
#print axioms A211384Rounding.TripleGrowth.odd_pair
