import A211384Track22JointFiveSortC

/-!
# A logarithmic saving for every arrangement of four deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E H : Nat}

theorem FiveLedger.total (h : FiveLedger A H p B C D E k) :
    FiveCharge A H (fiveSum p B C D E) (9995*k) 32 := by
  obtain ⟨_,_,_,_⟩ := h.top
  obtain ⟨_,_,_⟩ := h.bot
  have hs := h.large
  have hB := Nat.div_le_self B p
  have hC := Nat.div_le_self C p
  have hD := Nat.div_le_self D p
  have hE := Nat.div_le_self E p
  by_cases h10 : B/p≤C
  · by_cases h20 : B/p≤D
    · by_cases h30 : B/p≤E
      · exact h.order0 (by omega)
      by_cases h31 : C/p≤E
      · exact h.order1 (by omega)
      by_cases h32 : D/p≤E
      · exact h.order2 (by omega)
      exact h.order3 (by omega)
    by_cases h21 : C/p≤D
    · by_cases h31 : C/p≤E
      · exact h.order4 (by omega)
      by_cases h32 : D/p≤E
      · exact h.order5 (by omega)
      exact h.order6 (by omega)
    by_cases h32 : D/p≤E
    · exact h.order7 (by omega)
    exact h.order8 (by omega)
  by_cases h21 : C/p≤D
  · by_cases h31 : C/p≤E
    · exact h.order9 (by omega)
    by_cases h32 : D/p≤E
    · exact h.order10 (by omega)
    exact h.order11 (by omega)
  by_cases h32 : D/p≤E
  · exact h.order12 (by omega)
  exact h.order13 (by omega)

set_option exponentiation.threshold 12000

theorem FiveLayout.fee_bound (h : FiveLayout b p A B C D E)
    (hn : Prior n) (hh : 2*A<n) (hd : HighAt A d)
    (_hp : 2^(10000*k+100)≤p) (hp' : p<2^(10000*(k+1)+100)) (hk : 100≤k)
    (ht : ¬3∣p) (ho : E≤D ∧ D≤C ∧ C≤B ∧ B≤A)
    (hb : p∣B ∧ p∣C ∧ p∣D ∧ p∣E) (hs : 10^10≤E/p) :
    ∃ l : List Nat, l.length≤32 ∧ (∀ i∈l, 1<i ∧ i≤A) ∧
      Q p (B/p)*(Q p (C/p)*(Q p (D/p)*Q p (E/p))) ≤ fee (2^11000+1) l * (b^12*Q 2 d)^(9995*k) :=
  (h.ledger hn hh hd hp' hk ht ho hb hs).total

end A211384Rounding
#print axioms A211384Rounding.FiveLedger.total
#print axioms A211384Rounding.FiveLayout.fee_bound
