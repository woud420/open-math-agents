import A211384Track22RecoverScaleMove

/-!
# Rounding an enlarged interval outwards costs at most one unit of margin
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {D N E : ℕ} {μ : ℝ}

theorem scaleInside.round (h : scaleInside (μ*E) D (l+1) p x y)
    (hl : 1 ≤ μ) (he : 0 < E) :
    ∃ i j, scaleInside μ D l p i j ∧ E*i ≤ x ∧ y ≤ E*j := by
  let i := x/E
  let j := y/E+1
  have hx : E*i ≤ x := Nat.mul_div_le _ _
  have hx' : x ≤ E*(i+1) := (Nat.lt_div_mul_add (a:=x) he).le.trans
    (by rw [Nat.mul_succ,Nat.mul_comm E i])
  have hy : y ≤ E*j := (Nat.lt_div_mul_add (a:=y) he).le.trans
    (by unfold j;rw [Nat.mul_succ,Nat.mul_comm E (y/E)])
  have hy' : E*(j-1) ≤ y := by unfold j;rw [Nat.add_sub_cancel];exact Nat.mul_div_le _ _
  have ht : i ≤ j := Nat.le_of_mul_le_mul_left (hx.trans (h.2.2.trans hy)) he
  have hi : μ*(D*(p-1:ℝ)+(l+1:ℕ)) ≤ (i+1:ℕ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < E by exact_mod_cast he)
    rw [←mul_assoc,mul_comm (E:ℝ) μ]
    exact h.1.trans (by exact_mod_cast hx')
  have hj : ((j-1:ℕ):ℝ) ≤ μ*(D*(p:ℝ)-(l+1:ℕ)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < E by exact_mod_cast he)
    rw [←mul_assoc (E:ℝ) μ,mul_comm (E:ℝ) μ]
    exact le_trans (by exact_mod_cast hy') h.2.1
  rw [Nat.cast_sub (show 1 ≤ j from Nat.succ_pos _)] at hj
  push_cast at hi hj
  exact ⟨i,j,⟨by linarith,by linarith,ht⟩,hx,hy⟩

theorem scaleStable.up (h : scaleStable μ D l p) (hl : 1 ≤ μ)
    (hu : μ ≤ 6) (hp : 3 ≤ p) (hn : p ≤ N) (hd : 0 < D) (he : 0 < E)
    (he' : E ≤ 3) (hw : 18*D*N ≤ w) (hg : p ∉ interruptions μ D N E w) :
    scaleStable (μ*E) D (l+1) p := by
  intro x y hh
  obtain ⟨i,j,hi,hx,hy⟩ := hh.round hl he
  have hc := hi.const hl hu hp hn hd he he' hw hg
  have heq := (scale_move (p:=p) hc).mpr (Nat.mul_le_mul_left _ (h i j hi))
  exact (Nat.mul_le_mul_right _ (term_mono hy)).trans
    (heq.trans (Nat.mul_le_mul_right _ (term_mono hx)))

theorem scale_start (hp : 3 ≤ p) (he : D*p ≤ w) (hg : p ∉ changeSet D w)
    (hd : 0 < D) : scaleStable 1 D 0 p := by
  have hv := Nat.le_mul_of_pos_left p hd
  have hq : Q D (p-1) = Q D p := by
    exact by_contra fun hh => hg (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp,hv.trans he⟩,he,hh⟩)
  intro x y hh
  obtain ⟨hx,hy,_⟩ := hh
  rw [Nat.cast_zero,add_zero,one_mul] at hx
  rw [Nat.cast_zero,sub_zero,one_mul] at hy
  rw [show (p:ℝ)-1 = ((p-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]] at hx
  have hx' : D*(p-1) ≤ x := by exact_mod_cast hx
  have hy' : y ≤ D*p := by exact_mod_cast hy
  have hu : a (D*p)*a (p-1) ≤ a (D*(p-1))*a p :=
    (scale_move hq).mpr (by rw [Nat.mul_comm (a p)])
  exact (Nat.mul_le_mul_right _ (term_mono hy')).trans
    (hu.trans (Nat.mul_le_mul_right _ (term_mono hx')))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scaleInside.round
#print axioms A211384Rounding.LastFall.scaleStable.up
#print axioms A211384Rounding.LastFall.scale_start
