import A211384Track22RecoverThirdEnd

/-!
# Maximizing the product at the first contact
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure BestTie (n z x y : ℕ) : Prop extends FirstTie n z x y where
  best : ∀ u v, 2*z ≤ u → 3*z ≤ v → u*v < (n+1)*z → a u*a v ≤ a x*a y

theorem FirstTie.maximize (h : FirstTie n z x y) : ∃ u v, BestTie n z u v := by
  classical
  let P (k : ℕ) := ∃ u v, FirstTie n z u v ∧ a u*a v=k
  have bound (k : ℕ) (hk : P k) : k ≤ a n*a n := by
    obtain ⟨u,v,ht,rfl⟩ := hk
    have := ht.floor
    exact Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))
  have hh : P (a x*a y) := ⟨x,y,h,rfl⟩
  obtain ⟨u,v,ht,he⟩ := Nat.findGreatest_spec (bound _ hh) hh
  refine ⟨u,v,ht,?_⟩
  intro i j hi hj hf
  by_contra! hl
  have hp : P (a i*a j) :=
    ⟨i,j,⟨⟨h.base,hi,hj,hf,ht.contact.trans hl.le⟩,h.late,h.before,h.last⟩,rfl⟩
  rw [he] at hl
  exact Nat.findGreatest_is_greatest (P:=P) hl (bound _ hp) hp

theorem best_from_loss (hd : ¬ Prior n) : ∃ i z x y, i < n ∧ BestTie i z x y := by
  obtain ⟨i,z,x,y,hi,h⟩ := earliest_tie hd
  obtain ⟨u,v,ht⟩ := h.maximize
  exact ⟨i,z,u,v,hi,ht⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.maximize
#print axioms A211384Rounding.LastFall.best_from_loss
