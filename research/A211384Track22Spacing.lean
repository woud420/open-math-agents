import A211384Track22Uniform

/-!
# Transferring nearby small doubling quotients to a tripling bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem fivePrime : IsPrime 5 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h₁ := Nat.le_of_dvd (by decide : 0<5) hd
  have h₂ := Nat.pos_of_dvd_of_pos hd (by decide : 0<5)
  have h₃ : d≠2 := by intro hh;subst d;exact (by decide : ¬2∣5) hd
  have h₄ : d≠3 := by intro hh;subst d;exact (by decide : ¬3∣5) hd
  have h₅ : d≠4 := by intro hh;subst d;exact (by decide : ¬4∣5) hd
  omega

theorem term_mono (h : x≤y) : a x≤a y := by have := gap h; omega

theorem low_chain (_hx : 0<x) (hxy : y≤2*x) (hl : v≤2*y)
    (ha : Q 2 x≤b) (hb : Q 2 y≤c) : a v≤c*(b*a x) := by
  have h₁ := Nat.mul_le_mul_right (a x) ha
  have h₂ := Nat.mul_le_mul_right (a y) hb
  rw [quot] at h₁ h₂
  exact Nat.le_trans (term_mono hl)
    (Nat.le_trans h₂ (Nat.mul_le_mul_left c (Nat.le_trans (term_mono hxy) h₁)))

theorem low_middle (hx : 0<x) (hxy : y≤2*x) (hu : x≤u) (hv : u≤y)
    (ha : Q 2 x≤b) (hb : Q 2 y≤c) : Q 2 u≤c*b := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<u))
  rw [quot,Nat.mul_assoc]
  exact Nat.le_trans (low_chain hx hxy (by omega) ha hb)
    (Nat.mul_le_mul_left c (Nat.mul_le_mul_left b (term_mono hu)))

theorem Prior.spacing (h : Prior n) (hx : 40≤x) (hl : x+4≤y) (hu : y≤2*x)
    (hn : 2*y<n) (ha : Q 2 x≤b) (hb : Q 2 y≤c) :
    ∃ v, x≤5*v ∧ 5*v≤x+4 ∧ Q 3 v≤(c*b)*(c*b) := by
  let v := (x+4)/5
  let u := (x+2)/3
  have hv : x≤5*v ∧ 5*v≤x+4 := by unfold v;omega
  have ht : x≤3*u ∧ 3*u≤x+2 := by unfold u;omega
  have h₁ := low_middle (by omega) hu hv.1 (by omega) ha hb
  have h₂ := low_middle (by omega) hu ht.1 (by omega) ha hb
  have h₃ := h 2 5 v ⟨twoPrime,fivePrime,by decide⟩ (by omega) (by omega)
  have h₄ := h 2 3 u ⟨twoPrime,threePrime,by decide⟩ (by omega) (by omega)
  refine ⟨v,hv.1,hv.2,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v))
  rw [quot,Nat.mul_assoc]
  exact low_chain (by omega) (by omega) (by omega) (Nat.le_trans h₃ h₁) (Nat.le_trans h₄ h₂)

end A211384Rounding
#print axioms A211384Rounding.fivePrime
#print axioms A211384Rounding.term_mono
#print axioms A211384Rounding.low_chain
#print axioms A211384Rounding.low_middle
#print axioms A211384Rounding.Prior.spacing
