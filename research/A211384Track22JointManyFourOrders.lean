import A211384Track22JointManyFour

/-!
# The five interleavings of three ordered deletion intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D H : Nat}

theorem four_hits (h₁ : 1≤i → v≤B) (h₂ : 2≤i → v≤C)
    (h₃ : 3≤i → v≤D) (h₄ : 1≤j → v≤x) (h₅ : 2≤j → v≤y)
    (h₆ : 3≤j → v≤z) (h₇ : i≤3 ∧ j≤3 ∧ k=i+j) :
    k≤fiveHits v [B,C,D,x,y,z] := by
  have hs (i r s t : Nat) (h₀ : i≤3) (ha : 1≤i → v≤r)
      (hb : 2≤i → v≤s) (hc : 3≤i → v≤t) : i≤fiveHits v [r,s,t] := by
    by_cases hu : i=0
    · omega
    rw [five_hits_head (by omega : v≤4*r)]
    by_cases hu' : i=1
    · omega
    rw [five_hits_head (by omega : v≤4*s)]
    by_cases hu'' : i=2
    · omega
    rw [five_hits_head (by omega : v≤4*t)]
    omega
  change k≤fiveHits v ([B,C,D]++[x,y,z])
  rw [five_hits_append,h₇.2.2]
  exact Nat.add_le_add (hs _ _ _ _ h₇.1 h₁ h₂ h₃) (hs _ _ _ _ h₇.2.1 h₄ h₅ h₆)

theorem FourShort.gaps (h : FourShort A H p x y z B C D k) :
    x≤B ∧ y≤C ∧ z≤D := by
  obtain ⟨h₁,h₂,h₃⟩ := h.factors
  rw [h₁,h₂,h₃]
  exact ⟨Nat.le_mul_of_pos_left _ h.hl,Nat.le_mul_of_pos_left _ h.hl,Nat.le_mul_of_pos_left _ h.hl⟩

theorem FourShort.order0 (h : FourShort A H p x y z B C D k)
    (hh : C≤B ∧ D≤C ∧ x≤D ∧ y≤x ∧ z≤y) :
    FiveCharge A H (Q p x*(Q p y*Q p z)) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_⟩ := hh
  have ht := h.order.2.2.2.2
  have hx := h.big
  obtain ⟨f0,g0,b0⟩ := h.segment 1 C B (by omega) (by omega) (by omega)
    (four_hits (i:=1) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<C) (by omega : C≤B)
  obtain ⟨f1,g1,b1⟩ := h.segment 2 D C (by omega) (by omega) (by omega)
    (four_hits (i:=2) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl1 := five_log_mono (by omega : 0<D) (by omega : D≤C)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 x D (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl2 := five_log_mono (by omega : 0<x) (by omega : x≤D)
  obtain ⟨f3,g3,b3⟩ := h.segment 4 y x (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl3 := five_log_mono (by omega : 0<y) (by omega : y≤x)
  obtain ⟨f4,g4,b4⟩ := h.segment 5 z y (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl4 := five_log_mono (by omega : 0<z) (by omega : z≤y)
  apply h.finish ((g2.chain g1).chain g0) ((g3.chain g2).chain g1) ((g4.chain g3).chain g2) (by decide)
  unfold fourWidth
  simp only [fiveRate] at b0 b1 b2 b3 b4
  omega

theorem FourShort.order1 (h : FourShort A H p x y z B C D k)
    (hh : C≤B ∧ x≤C ∧ D≤x ∧ y≤D ∧ z≤y) :
    FiveCharge A H (Q p x*(Q p y*Q p z)) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_⟩ := hh
  have ht := h.order.2.2.2.2
  have hx := h.big
  obtain ⟨f0,g0,b0⟩ := h.segment 1 C B (by omega) (by omega) (by omega)
    (four_hits (i:=1) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<C) (by omega : C≤B)
  obtain ⟨f1,g1,b1⟩ := h.segment 2 x C (by omega) (by omega) (by omega)
    (four_hits (i:=2) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl1 := five_log_mono (by omega : 0<x) (by omega : x≤C)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 D x (by omega) (by omega) (by omega)
    (four_hits (i:=2) (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl2 := five_log_mono (by omega : 0<D) (by omega : D≤x)
  obtain ⟨f3,g3,b3⟩ := h.segment 4 y D (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl3 := five_log_mono (by omega : 0<y) (by omega : y≤D)
  obtain ⟨f4,g4,b4⟩ := h.segment 5 z y (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl4 := five_log_mono (by omega : 0<z) (by omega : z≤y)
  apply h.finish (g1.chain g0) ((g3.chain g2).chain g1) (g4.chain g3) (by decide)
  unfold fourWidth
  simp only [fiveRate] at b0 b1 b2 b3 b4
  omega

theorem FourShort.order2 (h : FourShort A H p x y z B C D k)
    (hh : C≤B ∧ x≤C ∧ y≤x ∧ D≤y ∧ z≤D) :
    FiveCharge A H (Q p x*(Q p y*Q p z)) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_⟩ := hh
  have ht := h.order.2.2.2.2
  have hx := h.big
  obtain ⟨f0,g0,b0⟩ := h.segment 1 C B (by omega) (by omega) (by omega)
    (four_hits (i:=1) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<C) (by omega : C≤B)
  obtain ⟨f1,g1,b1⟩ := h.segment 2 x C (by omega) (by omega) (by omega)
    (four_hits (i:=2) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl1 := five_log_mono (by omega : 0<x) (by omega : x≤C)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 y x (by omega) (by omega) (by omega)
    (four_hits (i:=2) (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl2 := five_log_mono (by omega : 0<y) (by omega : y≤x)
  have hl3 := five_log_mono (by omega : 0<D) (by omega : D≤y)
  obtain ⟨f4,g4,b4⟩ := h.segment 5 z D (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl4 := five_log_mono (by omega : 0<z) (by omega : z≤D)
  apply h.finish (g1.chain g0) (g2.chain g1) g4 (by decide)
  unfold fourWidth
  simp only [fiveRate] at b0 b1 b2 b4
  omega

theorem FourShort.order3 (h : FourShort A H p x y z B C D k)
    (hh : x≤B ∧ C≤x ∧ D≤C ∧ y≤D ∧ z≤y) :
    FiveCharge A H (Q p x*(Q p y*Q p z)) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_⟩ := hh
  have ht := h.order.2.2.2.2
  have hx := h.big
  obtain ⟨f0,g0,b0⟩ := h.segment 1 x B (by omega) (by omega) (by omega)
    (four_hits (i:=1) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<x) (by omega : x≤B)
  have hl1 := five_log_mono (by omega : 0<C) (by omega : C≤x)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 D C (by omega) (by omega) (by omega)
    (four_hits (i:=2) (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl2 := five_log_mono (by omega : 0<D) (by omega : D≤C)
  obtain ⟨f3,g3,b3⟩ := h.segment 4 y D (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl3 := five_log_mono (by omega : 0<y) (by omega : y≤D)
  obtain ⟨f4,g4,b4⟩ := h.segment 5 z y (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl4 := five_log_mono (by omega : 0<z) (by omega : z≤y)
  apply h.finish g0 (g3.chain g2) (g4.chain g3) (by decide)
  unfold fourWidth
  simp only [fiveRate] at b0 b2 b3 b4
  omega

theorem FourShort.order4 (h : FourShort A H p x y z B C D k)
    (hh : x≤B ∧ C≤x ∧ y≤C ∧ D≤y ∧ z≤D) :
    FiveCharge A H (Q p x*(Q p y*Q p z)) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_⟩ := hh
  have ht := h.order.2.2.2.2
  have hx := h.big
  obtain ⟨f0,g0,b0⟩ := h.segment 1 x B (by omega) (by omega) (by omega)
    (four_hits (i:=1) (j:=0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl0 := five_log_mono (by omega : 0<x) (by omega : x≤B)
  have hl1 := five_log_mono (by omega : 0<C) (by omega : C≤x)
  obtain ⟨f2,g2,b2⟩ := h.segment 3 y C (by omega) (by omega) (by omega)
    (four_hits (i:=2) (j:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl2 := five_log_mono (by omega : 0<y) (by omega : y≤C)
  have hl3 := five_log_mono (by omega : 0<D) (by omega : D≤y)
  obtain ⟨f4,g4,b4⟩ := h.segment 5 z D (by omega) (by omega) (by omega)
    (four_hits (i:=3) (j:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have hl4 := five_log_mono (by omega : 0<z) (by omega : z≤D)
  apply h.finish g0 g2 g4 (by decide)
  unfold fourWidth
  simp only [fiveRate] at b0 b2 b4
  omega

theorem FourShort.total (h : FourShort A H p x y z B C D k) :
    FiveCharge A H (Q p x*(Q p y*Q p z)) (9995*k) 32 := by
  obtain ⟨_,_,_,_,_⟩ := h.order
  obtain ⟨_,_,_⟩ := h.gaps
  by_cases h₁ : x≤D
  · exact h.order0 (by omega)
  by_cases h₂ : x≤C
  · by_cases h₃ : y≤D
    · exact h.order1 (by omega)
    exact h.order2 (by omega)
  by_cases h₃ : y≤D
  · exact h.order3 (by omega)
  exact h.order4 (by omega)

end A211384Rounding
#print axioms A211384Rounding.four_hits
#print axioms A211384Rounding.FourShort.total
