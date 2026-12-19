import A211384Track22JointFiveLedger

/-!
# Interleavings starting with three upper endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E H : Nat}

theorem FiveLedger.order0 (h : FiveLedger A H p B C D E k)
    (h₀ : C≤B ∧ D≤C ∧ E≤D ∧ (B/p)≤E ∧ (C/p)≤(B/p) ∧ (D/p)≤(C/p) ∧ (E/p)≤(D/p)) :
    FiveCharge A H (fiveSum p B C D E) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h₀
  obtain ⟨_,_,_,_⟩ := h.top
  obtain ⟨_,_,_⟩ := h.bot
  have hs := h.large
  have hB := Nat.div_le_self B p
  have hC := Nat.div_le_self C p
  have hD := Nat.div_le_self D p
  have hE := Nat.div_le_self E p
  obtain ⟨f0,g0,b0⟩ := h.segment 1 0 C B (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f1,g1,b1⟩ := h.segment 2 0 D C (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 0 E D (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f3,g3,b3⟩ := h.segment 4 0 (B/p) E (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f4,g4,b4⟩ := h.segment 4 1 (C/p) (B/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f5,g5,b5⟩ := h.segment 4 2 (D/p) (C/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f6,g6,b6⟩ := h.segment 4 3 (E/p) (D/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<C) (by omega : C≤B)
  have hl1 := five_log_mono (by omega : 0<D) (by omega : D≤C)
  have hl2 := five_log_mono (by omega : 0<E) (by omega : E≤D)
  have hl3 := five_log_mono (by omega : 0<(B/p)) (by omega : (B/p)≤E)
  have hl4 := five_log_mono (by omega : 0<(C/p)) (by omega : (C/p)≤(B/p))
  have hl5 := five_log_mono (by omega : 0<(D/p)) (by omega : (D/p)≤(C/p))
  have hl6 := five_log_mono (by omega : 0<(E/p)) (by omega : (E/p)≤(D/p))
  apply h.finish (((g3.chain g2).chain g1).chain g0)
    (((g4.chain g3).chain g2).chain g1)
    (((g5.chain g4).chain g3).chain g2)
    (((g6.chain g5).chain g4).chain g3) (by decide)
  unfold fiveLimit fiveWeight
  by_cases hp : p%3=1 <;>
    simp only [fiveBudget,hp,if_true,if_false,Nat.reduceSub] at b0 b1 b2 b3 b4 b5 b6 ⊢ <;>
    omega


theorem FiveLedger.order1 (h : FiveLedger A H p B C D E k)
    (h₀ : C≤B ∧ D≤C ∧ (B/p)≤D ∧ E≤(B/p) ∧ (C/p)≤E ∧ (D/p)≤(C/p) ∧ (E/p)≤(D/p)) :
    FiveCharge A H (fiveSum p B C D E) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h₀
  obtain ⟨_,_,_,_⟩ := h.top
  obtain ⟨_,_,_⟩ := h.bot
  have hs := h.large
  have hB := Nat.div_le_self B p
  have hC := Nat.div_le_self C p
  have hD := Nat.div_le_self D p
  have hE := Nat.div_le_self E p
  obtain ⟨f0,g0,b0⟩ := h.segment 1 0 C B (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f1,g1,b1⟩ := h.segment 2 0 D C (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 0 (B/p) D (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f3,g3,b3⟩ := h.segment 3 1 E (B/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f4,g4,b4⟩ := h.segment 4 1 (C/p) E (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f5,g5,b5⟩ := h.segment 4 2 (D/p) (C/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f6,g6,b6⟩ := h.segment 4 3 (E/p) (D/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<C) (by omega : C≤B)
  have hl1 := five_log_mono (by omega : 0<D) (by omega : D≤C)
  have hl2 := five_log_mono (by omega : 0<(B/p)) (by omega : (B/p)≤D)
  have hl3 := five_log_mono (by omega : 0<E) (by omega : E≤(B/p))
  have hl4 := five_log_mono (by omega : 0<(C/p)) (by omega : (C/p)≤E)
  have hl5 := five_log_mono (by omega : 0<(D/p)) (by omega : (D/p)≤(C/p))
  have hl6 := five_log_mono (by omega : 0<(E/p)) (by omega : (E/p)≤(D/p))
  apply h.finish ((g2.chain g1).chain g0)
    (((g4.chain g3).chain g2).chain g1)
    (((g5.chain g4).chain g3).chain g2)
    ((g6.chain g5).chain g4) (by decide)
  unfold fiveLimit fiveWeight
  by_cases hp : p%3=1 <;>
    simp only [fiveBudget,hp,if_true,if_false,Nat.reduceSub] at b0 b1 b2 b3 b4 b5 b6 ⊢ <;>
    omega


theorem FiveLedger.order2 (h : FiveLedger A H p B C D E k)
    (h₀ : C≤B ∧ D≤C ∧ (B/p)≤D ∧ (C/p)≤(B/p) ∧ E≤(C/p) ∧ (D/p)≤E ∧ (E/p)≤(D/p)) :
    FiveCharge A H (fiveSum p B C D E) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h₀
  obtain ⟨_,_,_,_⟩ := h.top
  obtain ⟨_,_,_⟩ := h.bot
  have hs := h.large
  have hB := Nat.div_le_self B p
  have hC := Nat.div_le_self C p
  have hD := Nat.div_le_self D p
  have hE := Nat.div_le_self E p
  obtain ⟨f0,g0,b0⟩ := h.segment 1 0 C B (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f1,g1,b1⟩ := h.segment 2 0 D C (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 0 (B/p) D (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f3,g3,b3⟩ := h.segment 3 1 (C/p) (B/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f4,g4,b4⟩ := h.segment 3 2 E (C/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f5,g5,b5⟩ := h.segment 4 2 (D/p) E (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f6,g6,b6⟩ := h.segment 4 3 (E/p) (D/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<C) (by omega : C≤B)
  have hl1 := five_log_mono (by omega : 0<D) (by omega : D≤C)
  have hl2 := five_log_mono (by omega : 0<(B/p)) (by omega : (B/p)≤D)
  have hl3 := five_log_mono (by omega : 0<(C/p)) (by omega : (C/p)≤(B/p))
  have hl4 := five_log_mono (by omega : 0<E) (by omega : E≤(C/p))
  have hl5 := five_log_mono (by omega : 0<(D/p)) (by omega : (D/p)≤E)
  have hl6 := five_log_mono (by omega : 0<(E/p)) (by omega : (E/p)≤(D/p))
  apply h.finish ((g2.chain g1).chain g0)
    ((g3.chain g2).chain g1)
    (((g5.chain g4).chain g3).chain g2)
    (g6.chain g5) (by decide)
  unfold fiveLimit fiveWeight
  by_cases hp : p%3=1 <;>
    simp only [fiveBudget,hp,if_true,if_false,Nat.reduceSub] at b0 b1 b2 b3 b4 b5 b6 ⊢ <;>
    omega


theorem FiveLedger.order3 (h : FiveLedger A H p B C D E k)
    (h₀ : C≤B ∧ D≤C ∧ (B/p)≤D ∧ (C/p)≤(B/p) ∧ (D/p)≤(C/p) ∧ E≤(D/p) ∧ (E/p)≤E) :
    FiveCharge A H (fiveSum p B C D E) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h₀
  obtain ⟨_,_,_,_⟩ := h.top
  obtain ⟨_,_,_⟩ := h.bot
  have hs := h.large
  have hB := Nat.div_le_self B p
  have hC := Nat.div_le_self C p
  have hD := Nat.div_le_self D p
  have hE := Nat.div_le_self E p
  obtain ⟨f0,g0,b0⟩ := h.segment 1 0 C B (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f1,g1,b1⟩ := h.segment 2 0 D C (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 0 (B/p) D (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f3,g3,b3⟩ := h.segment 3 1 (C/p) (B/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f4,g4,b4⟩ := h.segment 3 2 (D/p) (C/p) (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  obtain ⟨f6,g6,b6⟩ := h.segment 4 3 (E/p) E (by omega) (by omega) (by omega)
    (by unfold FiveTop;omega) (by unfold FiveTop;omega) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<C) (by omega : C≤B)
  have hl1 := five_log_mono (by omega : 0<D) (by omega : D≤C)
  have hl2 := five_log_mono (by omega : 0<(B/p)) (by omega : (B/p)≤D)
  have hl3 := five_log_mono (by omega : 0<(C/p)) (by omega : (C/p)≤(B/p))
  have hl4 := five_log_mono (by omega : 0<(D/p)) (by omega : (D/p)≤(C/p))
  have hl6 := five_log_mono (by omega : 0<(E/p)) (by omega : (E/p)≤E)
  apply h.finish ((g2.chain g1).chain g0)
    ((g3.chain g2).chain g1)
    ((g4.chain g3).chain g2)
    g6 (by decide)
  unfold fiveLimit fiveWeight
  by_cases hp : p%3=1 <;>
    simp only [fiveBudget,hp,if_true,if_false,Nat.reduceSub] at b0 b1 b2 b3 b4 b6 ⊢ <;>
    omega

end A211384Rounding
#print axioms A211384Rounding.FiveLedger.order0
#print axioms A211384Rounding.FiveLedger.order1
#print axioms A211384Rounding.FiveLedger.order2
#print axioms A211384Rounding.FiveLedger.order3
