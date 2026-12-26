import A211384Track22RecoverScaleWord

/-!
# A quotient change can interrupt just one of a family of disjoint intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {D N E R : ℕ} {μ : ℝ}

theorem scale_change (hx : 1 < x) (hy : x ≤ y) (hb : E*y ≤ w)
    (hp : 0 < E) (hh : Q E x ≠ Q E y) :
    ∃ t ∈ changeSet E w, x < t ∧ t ≤ y := by
  induction y,hy using Nat.le_induction with
  | base => exact (hh rfl).elim
  | succ i hi ih =>
    by_cases he : Q E i = Q E (i+1)
    · obtain ⟨t,ht,ha,hh'⟩ := ih ((Nat.mul_le_mul_left _ (Nat.le_succ i)).trans hb)
        (fun h => hh (h.trans he))
      exact ⟨t,ht,ha,by omega⟩
    have hv := Nat.le_mul_of_pos_left (i+1) hp
    exact ⟨i+1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),hb,by simpa using he⟩,by omega,le_rfl⟩

def scaleBand (μ : ℝ) (D p t : ℕ) : Prop :=
  μ*(D*(p-1:ℝ)) < t ∧ t ≤ μ*(D*(p:ℝ))

noncomputable def interruptions (μ : ℝ) (D N E w : ℕ) : Finset ℕ := by
  classical
  exact (Icc 3 N).filter fun p => ∃ t ∈ changeSet E w, scaleBand μ D p t

theorem scale_disjoint (hμ : 1 ≤ μ) (hl : scaleBand μ D i t)
    (hr : scaleBand μ D j t) : i = j := by
  have ht {i j : ℕ} (hi : scaleBand μ D i t) (hj : scaleBand μ D j t) : j ≤ i := by
    by_contra! h
    have hs : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have hμ' : 0 ≤ μ := by linarith
    exact hj.1.not_ge (hi.2.trans (by gcongr;linarith))
  exact Nat.le_antisymm (ht hr hl) (ht hl hr)

theorem interruptions_card (hμ : 1 ≤ μ) :
    #(interruptions μ D N E w) ≤ #(changeSet E w) := by
  classical
  have h (p : ℕ) (hp : p ∈ interruptions μ D N E w) :
      ∃ t ∈ changeSet E w, scaleBand μ D p t := (mem_filter.mp hp).2
  choose! f hf hg using h
  apply card_le_card_of_injOn f (fun _ hp => hf _ hp)
  intro i hi j hj he
  exact scale_disjoint hμ (hg _ hi) (he.symm ▸ hg _ hj : scaleBand μ D j (f i))

theorem scale_const (hμ : 1 ≤ μ) (hd : 0 < D) (hp : 3 ≤ p) (hn : p ≤ N)
    (he : 0 < E) (hx : μ*(D*(p-1:ℝ)) ≤ x) (hy : (y:ℝ) ≤ μ*(D*(p:ℝ)))
    (hxy : x ≤ y) (hb : E*y ≤ w) (hg : p ∉ interruptions μ D N E w) :
    Q E x = Q E y := by
  classical
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd
  have h₂ : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hl : 1 < x := by
    have hm : 1 < (x:ℝ) := lt_of_lt_of_le (show 1 < (p:ℝ)-1 by linarith)
      ((le_mul_of_one_le_left (by linarith) h₁).trans
        ((le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hμ).trans hx))
    exact_mod_cast hm
  by_contra hh
  obtain ⟨t,ht,ha,hb'⟩ := scale_change hl hxy hb he hh
  exact hg (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hn⟩,t,ht,hx.trans_lt (by exact_mod_cast ha),
    le_trans (by exact_mod_cast hb') hy⟩)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_change
#print axioms A211384Rounding.LastFall.scale_disjoint
#print axioms A211384Rounding.LastFall.interruptions_card
#print axioms A211384Rounding.LastFall.scale_const
