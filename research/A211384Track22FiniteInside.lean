import A211384Track22FiniteFixed

/-!
# Large jumps inside the original prefix
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.restrictTo (h : Prior n) (hl : m≤n) : Prior m :=
  fun _ _ _ hp hx he => h _ _ _ hp hx (Nat.lt_of_lt_of_le he hl)

theorem fixed_prior (hn : ¬LowBounded) (n : Nat) : Prior n := by
  apply Classical.byContradiction
  intro hh
  apply hn
  refine fun _ => ⟨n,?_⟩
  intro m x h hx _
  exact Nat.lt_of_not_ge (fun h' => hh (h.restrictTo (by omega)))

def riseCost (f : Nat → Nat) : Nat → Nat
  | 0 => max 2 (f 0)
  | i+1 => max (riseCost f i) (f (i+1))

theorem riseCost_ge (f : Nat → Nat) (k : Nat) : 2≤riseCost f k := by
  induction k with
  | zero => exact Nat.le_max_left _ _
  | succ i ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

theorem riseCost_dominates (f : Nat → Nat) (hl : d≤k) : f d≤riseCost f k := by
  induction k with
  | zero => rw [show d=0 by omega];exact Nat.le_max_right _ _
  | succ i ih =>
    by_cases he : d=i+1
    · rw [he];exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem finite_inside (f : Nat → Nat) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ p d y, FixedRange p ∧ d≤oddPrice (riseCost f) b 7 ∧ t≤y ∧ y≤x ∧
        FixedJump p d y ∧ f d*a (y-1)<a y := by
  rcases above_or_bounded with hg|⟨v,hv⟩
  case inr => exact ⟨v,fun n x h hx hn _=>by have := hv n h;omega⟩
  let g := riseCost f
  let B := oddPrice g b 6
  let C := g B
  let D := g (C*B)
  have hc : 2≤C := riseCost_ge f _
  have hd : 2≤D := riseCost_ge f _
  have hprice : oddPrice g b 7=C*B := by
    change max 2 C * B = C*B
    rw [Nat.max_eq_right hc]
  have hb : B≤C*B := Nat.le_mul_of_pos_left B (by omega)
  obtain ⟨u,hu⟩ := finite_absolute (C*B) 1
  let T := t+u+3
  obtain ⟨v,hv⟩ := hg.double_odd_rule B T C D hc hd
  obtain ⟨l,hl⟩ := hg.odd_small B 1
  obtain ⟨w,hw⟩ := finite_odd_variable g b (T+v+l)
  refine ⟨w,?_⟩
  intro n x h hx hn he
  apply Classical.byContradiction
  intro hf
  have hh : Prior (2*x+1) := h.restrictTo (by omega)
  have stop (e) (h₁ : e≤C*B) : NoOneRise (2*x+1) e T (g e) := by
    intro y hy hi ho hr hq hm hj
    have h₂ := Nat.le_trans hq h₁
    obtain ⟨p,hp,ha,h₃,h₄⟩ := hu n y ⟨h,⟨by omega,by omega,h₂⟩,ho⟩ (by omega) hr (by omega)
    apply hf
    refine ⟨p,Q 2 y,y,⟨hp.prime,h₃,h₄⟩,?_,by omega,by omega,⟨ho,hr,hp,ha,rfl,hm⟩,?_⟩
    · change Q 2 y ≤ oddPrice g b 7
      rw [hprice]
      exact h₂
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (riseCost_dominates f hq)) hj
  obtain ⟨y,d,hy,hi,ho,hq,hd',hm,hj⟩ := hw n x h hx hn he
  have h₂ : Q 2 y≤B := Nat.le_trans hq hd'
  have h₃ : ¬3∣y := by
    intro h₀
    have := hl _ _ h (by omega) (by omega) ho (.inl h₀) h₂
    omega
  have h₄ := hv _ y (stop B hb) (stop _ (Nat.le_refl _))
    ⟨hh,⟨by omega,by omega,h₂⟩,ho⟩ (by omega)
  have hr : y%3=1 := by omega
  obtain ⟨p,hp,ha,h₅,h₆⟩ := hu n y ⟨h,⟨by omega,by omega,Nat.le_trans h₂ hb⟩,ho⟩
    (by omega) hr (by omega)
  apply hf
  refine ⟨p,Q 2 y,y,⟨hp.prime,h₅,h₆⟩,?_,by omega,hi,⟨ho,hr,hp,ha,rfl,hm⟩,?_⟩
  · change Q 2 y ≤ oddPrice g b 7
    rw [hprice]
    exact Nat.le_trans h₂ hb
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (riseCost_dominates f hq)) hj

end A211384Rounding
#print axioms A211384Rounding.fixed_prior
#print axioms A211384Rounding.finite_inside
