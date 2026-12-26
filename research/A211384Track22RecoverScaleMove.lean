import A211384Track22RecoverScaleChange

/-!
# Transport of a relative step inside an interval with changing endpoints
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {D N E : ℕ} {μ : ℝ}

def scaleInside (μ : ℝ) (D l p x y : ℕ) : Prop :=
  μ*(D*(p-1:ℝ)+l) ≤ x ∧ (y:ℝ) ≤ μ*(D*(p:ℝ)-l) ∧ x ≤ y

def scaleStable (μ : ℝ) (D l p : ℕ) : Prop :=
  ∀ x y, scaleInside μ D l p x y → a y*a (p-1) ≤ a x*a p

theorem scaleInside.outer (h : scaleInside μ D l p x y) (hl : 1 ≤ μ) :
    μ*(D*(p-1:ℝ)) ≤ x ∧ (y:ℝ) ≤ μ*(D*(p:ℝ)) := by
  have ht : 0 ≤ μ := by linarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Nat.cast_nonneg l)) ht) h.1,h.2.1.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Nat.cast_nonneg l)) ht)⟩

theorem scaleInside.width (h : scaleInside μ D l p x y) (hl : 1 ≤ μ)
    (hu : μ ≤ 6) (hb : p ≤ N) (he : E ≤ 3) (hw : 18*D*N ≤ w) : E*y ≤ w := by
  have ht := (h.outer hl).2
  have hi : (y:ℝ) ≤ 6*(D*(N:ℝ)) := ht.trans (by gcongr)
  have hv : y ≤ 6*(D*N) := by exact_mod_cast hi
  exact (Nat.mul_le_mul he hv).trans (le_trans (le_of_eq (by ring)) hw)

theorem scaleInside.const (h : scaleInside μ D l p x y) (hl : 1 ≤ μ)
    (hu : μ ≤ 6) (hp : 3 ≤ p) (hn : p ≤ N) (hd : 0 < D) (he : 0 < E)
    (he' : E ≤ 3) (hw : 18*D*N ≤ w) (hg : p ∉ interruptions μ D N E w) :
    Q E x = Q E y :=
  scale_const hl hd hp hn he (h.outer hl).1 (h.outer hl).2 h.2.2
    (h.width hl hu hn he' hw) hg

theorem scale_move (hp : Q E x = Q E y) :
    a (E*y)*a (p-1) ≤ a (E*x)*a p ↔
      Q E x*(a y*a (p-1)) ≤ Q E x*(a x*a p) := by
  rw [←quot E y,←quot E x,←hp,Nat.mul_assoc,Nat.mul_assoc]

theorem scaleStable.down (h : scaleStable (μ*E) D l p) (hl : 1 ≤ μ)
    (hu : μ ≤ 6) (hp : 3 ≤ p) (hn : p ≤ N) (hd : 0 < D) (he : 0 < E)
    (he' : E ≤ 3) (hw : 18*D*N ≤ w) (hg : p ∉ interruptions μ D N E w) :
    scaleStable μ D (l+1) p := by
  intro x y hh
  have hc := hh.const hl hu hp hn hd he he' hw hg
  have ht : 0 ≤ μ := by linarith
  have hx := hh.1
  have hy := hh.2.1
  have hx' : μ*(D*(p-1:ℝ)+l) ≤ x := le_trans (mul_le_mul_of_nonneg_left
    (by push_cast;linarith) ht) hx
  have hy' : (y:ℝ) ≤ μ*(D*(p:ℝ)-l) :=
    hy.trans (mul_le_mul_of_nonneg_left (by push_cast;linarith) ht)
  have hi : scaleInside (μ*E) D l p (E*x) (E*y) := by
    unfold scaleInside
    push_cast
    rw [mul_comm μ (E:ℝ),mul_assoc,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx' (by positivity),
      mul_le_mul_of_nonneg_left hy' (by positivity),Nat.mul_le_mul_left _ hh.2.2⟩
  have hh' := (scale_move hc).mp (h _ _ hi)
  have hx₀ : 0 < (x:ℝ) := lt_of_lt_of_le
    (by have : 0 < (p:ℝ)-1 := by linarith [show (3:ℝ) ≤ p by exact_mod_cast hp]
        have := zero_lt_one.trans_le hl
        positivity) (hh.outer hl).1
  exact Nat.le_of_mul_le_mul_left hh' (q_pos he (by exact_mod_cast hx₀))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scaleInside.outer
#print axioms A211384Rounding.LastFall.scaleInside.width
#print axioms A211384Rounding.LastFall.scaleInside.const
#print axioms A211384Rounding.LastFall.scale_move
#print axioms A211384Rounding.LastFall.scaleStable.down
