import A211384Track22ActualInitial

/-!
# A first failed comparison with the largest possible denominator
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure FirstTilt (n z x y : ℕ) : Prop extends Tilt n z x y where
  before : ∀ i j u v, i < n → ¬ Tilt i j u v
  last : ∀ j u v, Tilt n j u v → j ≤ z

theorem Tilt.takeFirst (h : Tilt n z x y) :
    ∃ i j u v, i ≤ n ∧ FirstTilt i j u v := by
  classical
  let P (i : ℕ) := ∃ j u v, Tilt i j u v
  have hp : ∃ i, P i := ⟨n,z,x,y,h⟩
  let i := Nat.find hp
  have hi : i ≤ n := Nat.find_min' hp ⟨z,x,y,h⟩
  have he : P i := Nat.find_spec hp
  let F (j : ℕ) := ∃ u v, Tilt i j u v
  let j := Nat.findGreatest F i
  have hb (d : ℕ) (hd : F d) : d ≤ i := by
    obtain ⟨u,v,hg⟩ := hd
    have := hg.floor
    omega
  obtain ⟨d,hd⟩ := he
  have hj : F j := Nat.findGreatest_spec (hb d hd) hd
  obtain ⟨u,v,ht⟩ := hj
  refine ⟨i,j,u,v,hi,ht,?_,?_⟩
  · intro i' j' u' v' hl hh
    exact Nat.find_min hp hl ⟨j',u',v',hh⟩
  intro j' u' v' hg
  have hd' : F j' := ⟨u',v',hg⟩
  exact Nat.le_of_not_lt fun hl =>
    Nat.findGreatest_is_greatest (P:=F) hl (hb j' hd') hd'

theorem FirstTilt.tight (h : FirstTilt n z x y) : n*z ≤ x*y := by
  have hn := h.floor
  have hz := h.base
  apply Nat.le_of_not_gt
  intro he
  have hh := (Nat.mul_le_mul_right (a z) (term_mono (Nat.sub_le n 1))).trans_lt h.loss
  exact h.before (n-1) z x y (by omega) ⟨h.base,h.left,h.right,by
    rw [Nat.sub_add_cancel (by omega)]; exact he,hh⟩

theorem FirstTilt.small (h : FirstTilt n z x y) : x < 4*z ∧ y < 9*z := by
  have hz := h.base
  have hx := h.left
  have hy := h.right
  have hn := h.floor
  constructor
  · apply lt_of_not_ge
    intro he
    rcases h.split_left he with ht|ht
    · have hh := (Nat.mul_le_mul_right y he).trans_lt h.fit
      rw [Nat.mul_right_comm 4 z y] at hh
      have := Nat.lt_of_mul_lt_mul_right hh
      exact h.before _ _ _ _ (by omega : 2*y < n) ht
    have := h.last _ _ _ ht
    omega
  apply lt_of_not_ge
  intro he
  rcases h.split_right he with ht|ht
  · have hh := (Nat.mul_le_mul_left x he).trans_lt h.fit
    rw [Nat.mul_left_comm,←Nat.mul_assoc] at hh
    have := Nat.lt_of_mul_lt_mul_right hh
    exact h.before _ _ _ _ (by omega : 3*x < n) ht
  have := h.last _ _ _ ht
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Tilt.takeFirst
#print axioms A211384Rounding.LastFall.FirstTilt.tight
#print axioms A211384Rounding.LastFall.FirstTilt.small
