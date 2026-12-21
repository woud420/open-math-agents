import A211384Track22FiniteOrbitLayerEscape

/-!
# The repeated primes occur at distinct growing divisor indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_chain (hq : 0<q) (ht : IsPrime t) (hx : 0<x)
    (hs : orbitLayerRun q (orbitLayerOutside q z m) t b (k+1) x) :
    ∃ f : ℕ → ℕ, (∀ j, j≤k → m<f j ∧ f j∣x ∧
      t∣originPiece q (a z) (f j) ∧ t∣multiplier (q*f j) ∧
      (orbitLayerOutside q z m).factorization t+j*b < (a (q*f j)).factorization t ∧
      (a (q*f j)).factorization t ≤ (orbitLayerOutside q z m).factorization t+(j+1)*b) ∧
      (∀ j, j<k → f j∣f (j+1) ∧ f j < f (j+1)) := by
  induction k generalizing x with
  | _ =>
    rw [orbitLayerRun] at hs
    obtain ⟨u,hu,hv,hi,hm,hl,he,hrest⟩ := hs
    have hp := (orbit_layer_outside hq (z:=z) hu (lt_of_lt_of_le ht.large
      (Nat.le_of_dvd (origin_piece_pos hq hu (orbitLayerOutside q z m)) hi))).1
    have hd : t∣originPiece q (a z) u :=
      Nat.dvd_trans hi (origin_piece_drop hq hu (Nat.dvd_mul_right ..))
    first
    | exact ⟨fun _ => u,fun j hj => by
        obtain rfl : j=0 := by omega
        exact ⟨hp,hv,hd,hm,hl,he⟩,fun j hj => by omega⟩
    | rename_i k ih
      obtain ⟨f,hf,hg⟩ := ih hu hrest
      refine ⟨fun j => if j≤k then f j else u,?_,?_⟩
      · intro j hj
        by_cases h : j≤k
        · simp only [if_pos h]
          obtain ⟨h₁,h₂,h₃⟩ := hf j h
          exact ⟨h₁,Nat.dvd_trans h₂ hv,h₃⟩
        obtain rfl : j=k+1 := by omega
        simp only [if_neg h]
        exact ⟨hp,hv,hd,hm,hl,he⟩
      intro j hj
      simp only [if_pos (show j≤k by omega)]
      by_cases h : j<k
      · simp only [if_pos (show j+1≤k by omega)]
        exact hg j h
      obtain rfl : j=k := by omega
      simp only [if_neg (show ¬j+1≤j by omega)]
      obtain ⟨_,hdiv,_,_,_,hval⟩ := hf j (le_refl _)
      refine ⟨hdiv,lt_of_le_of_ne (Nat.le_of_dvd hu hdiv) ?_⟩
      intro heq
      rw [heq] at hval
      exact (not_le_of_gt hl) hval

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_chain
