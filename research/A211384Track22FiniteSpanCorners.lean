import A211384Track22FiniteSpanTen

/-!
# The three closest supports containing seven, eleven and thirteen
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_close_seven (h : Prior n) (hp : IsPrime 7)
    (hx : 5≤x) (ht : t=17 ∨ t=19 ∨ t=23) (hc : SpanSupport 7 11 13 t x)
    (heq : d=7*(11*(13*(t*x)))) (hd : d≤2*u) (he : 5*d≤6*v) (hn : v<n)
    (hu : a u*a v<w*modulus d) (hw : ThirdRange n d (w^2*d^3) 900) :
    SmallerFour n d (w^2*d^3) := by
  obtain ⟨i,hi⟩ : ∃ i,
      SpanLayout 7 11 13 t 0 i 201 6 5 (if t=17 then 13 else if t=19 then 14 else 17) 5 ∧
      ((t=17 ∧ i=262) ∨ (t=19 ∧ i=293) ∨ (t=23 ∧ i=355)) := by
    rcases ht with rfl|rfl|rfl
    · exact ⟨262,by simp only [SpanLayout,SpanTiles,SpanBox,if_true];decide⟩
    · exact ⟨293,by simp only [SpanLayout,SpanTiles,SpanBox,if_true];decide⟩
    exact ⟨355,by simp only [SpanLayout,SpanTiles,SpanBox,if_true];decide⟩
  obtain ⟨hf,hg⟩ := hi
  subst d
  have hi := h.span_layout_loss hp (by decide) (by decide) (by omega) (by omega) hf hc
    hd he hn hu
  let d := 7*(11*(13*(t*x)))
  have hl : 17017*x≤d ∧ d≤23023*x := by unfold d;rcases ht with rfl|rfl|rfl <;> omega
  have ha := (hw.self (by decide)).1.1 (143*x) (by
    have hp := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 13≤2*(143*x))
      (by omega : 11≤2*(143*x))) (by omega : 161*x≤2*(143*x))
    change d≤_
    rw [Nat.pow_succ,Nat.pow_two]
    omega) (by unfold d at hl;omega)
  have hb : 6*w≤a (143*x) := by
    rw [Nat.mul_comm]
    apply Nat.le_trans _ ha
    apply Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
    apply Nat.le_trans _ (Nat.le_self_pow (by decide) _)
    unfold d at hl;omega
  change a (143*x)*a (11*t*x)*a (13*t*x)<_ at hi
  obtain ⟨j,hj,hl',hh⟩ : ∃ j, d≤91*j ∧ 13*j≤d ∧
      ((j≤2*(143*x) ∧ 7*j≤10*(11*t*x) ∧ a (143*x)*a (11*t*x)<w*j*modulus j) ∨
       (d≤77*j ∧ j≤3*(143*x) ∧ 5*j≤6*(13*t*x) ∧
         a (143*x)*a (13*t*x)<w*j*modulus j)) := by
    by_cases ht' : t=17
    · have hi' : i=262 := by omega
      have hv := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _
        (term_mono (by rw [ht'];omega : 201*x≤13*t*x)))
      have hs := Nat.lt_of_mul_lt_mul_right hv
      rw [ht',hi'] at hs
      obtain ⟨j,hj,hj',hj''⟩ := tenths_modulus (by omega) (by omega) (by omega)
        (by omega) hs
      refine ⟨j,?_,?_,.inl ?_⟩ <;> (try unfold d) <;> rw [ht'] <;> omega
    have ht'' : 201*x≤11*t*x := by rcases ht with rfl|rfl|rfl <;> omega
    rw [Nat.mul_right_comm (a (143*x))] at hi
    have hv := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (term_mono ht''))
    have hs := Nat.lt_of_mul_lt_mul_right hv
    have he : 2≤13*t*x ∧ 13*t*x ≤ i*x ∧ 2*(i*x-13*t*x)≤13*t*x ∧
        5*(i*x)≤6*(13*t*x) ∧ i*x≤3*(143*x) ∧ 13*(i*x)≤d := by
      unfold d;rcases hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    obtain ⟨j,hj,hj',hj''⟩ := tenths_modulus (by omega) (by omega) (by omega)
      (by omega) hs
    have hy : d≤77*j := by unfold d;rcases ht with rfl|rfl|rfl <;> omega
    exact ⟨j,by omega,by omega,.inr ⟨hy,by omega,by omega,hj''⟩⟩
  change 5*d≤6*v at he
  change ThirdRange n d (w^2*d^3) 900 at hw
  have hs : w*j*j^2≤w^2*d^3 := by
    rw [Nat.mul_assoc,Nat.mul_comm j (j^2),←Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_left (by omega) _)
  rcases hh with ⟨h₁,h₂,h₃⟩|⟨hj',h₁,h₂,h₃⟩
  · have hv := Nat.le_trans (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by omega : 0<j) (n:=2))) hs
    have ha := Nat.lt_of_lt_of_le h₃ (Nat.mul_le_mul_right _ hv)
    have hf := h.span_tenths (by omega) h₁ h₂ (by rcases ht with rfl|rfl|rfl <;> omega)
      (by omega) (hw j (by omega) (by omega)) ha
    exact ⟨j,143*x,11*t*x,by omega,hl',by omega,h₂,.inl h₁,by omega,
      by rcases ht with rfl|rfl|rfl <;> omega,hf,ha⟩
  have hp := (hw.weaken hs (by decide : 77*10≤900)).step hj' (by omega : j≤d)
  obtain ⟨z,r,s,hz,hz',hd',he',ho,hr,ht',ha,hb⟩ := h.span_ten (by
    rcases ht with rfl|rfl|rfl <;> omega) h₁ h₂ (by rcases ht with rfl|rfl|rfl <;> omega)
    (by omega) hp h₃
  exact ⟨z,r,s,by omega,by omega,hd',he',ho,hr,ht',ha,Nat.lt_of_lt_of_le hb
    (Nat.mul_le_mul_right _ hs)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_close_seven
