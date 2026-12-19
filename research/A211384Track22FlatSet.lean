import A211384Track22LowFloor

/-!
# Simultaneous exact quotient equalities at an earlier jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


/-- Large deleted cofactors at this jump all attain the same lower bound. -/
def Shared (n t b : Nat) :=
  ∃ u c y, t≤u ∧ 1<u ∧ c≤b ∧ Lower n 2 u c ∧ FlatStart n c y ∧
    ThreeLarge y u ∧ (2∣y ∨ (¬3∣y ∧ ¬5∣y))

theorem AboveTwo.shared (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b → Shared n t b := by
  have ht := hg.three_large b
  let v := fun u => Classical.choose (ht u)
  obtain ⟨j,hj⟩ := hg.triples ((b*b)*(b*b))
  obtain ⟨k,hk⟩ := hg.odd_small b b
  obtain ⟨w,hw⟩ := low_floor b (t+2) (fun u => v u+u+44+5*j+k)
  refine ⟨w,?_⟩
  intro n x h hx hl hc
  obtain ⟨u,c,z,hu,_,hb,hf,hz,hi,he⟩ := hw n x hx hl hc
  have h₁ := Nat.mul_le_mul hb hb
  have h₂ := Nat.mul_le_mul h₁ h₁
  obtain ⟨y,hy,hl',ha,hd,_,hm⟩ := h.near (by omega) hi (Nat.le_of_eq he)
    (Nat.lt_of_le_of_lt h₂ (hj _ (by omega)))
  have hh := hf y (by omega) (by omega)
  have h₃ := Nat.le_trans hm (Nat.mul_le_mul_right _ hb)
  have h₄ := Classical.choose_spec (ht u) n y h (by change v u≤y;omega) (by omega)
    (Nat.le_trans hd hb) h₃
  refine ⟨u,c,y,by omega,by omega,hb,hf,⟨h,by omega,by omega,by omega,ha,hm⟩,h₄,?_⟩
  by_cases ho : 2∣y
  · exact .inl ho
  have hh' : ¬(3∣y ∨ 5∣y) := fun hv => Nat.not_le_of_lt
    (hk n y h (by omega) (by omega) ho hv (Nat.le_trans hd hb)) h₃
  exact .inr ⟨fun h => hh' (.inl h),fun h => hh' (.inr h)⟩

theorem Shared.equalities (hs : Shared n t b) :
    ∃ y p q u v, IsPrime p ∧ IsPrime q ∧ p≠2 ∧ q≠2 ∧ p≠q ∧
      y=p*u ∧ y=q*v ∧ 2*y<n ∧ t≤u ∧ t≤v ∧ Q 2 u=Q 2 y ∧ Q 2 v=Q 2 y ∧
      Q 2 y≤b ∧ Q 2 y<Q 2 (y-1) ∧ a y≤Q 2 y*modulus y := by
  obtain ⟨w,c,y,hw,hw',hc,hl,hy,hh,_⟩ := hs
  obtain ⟨p,q,u,v,hp,hq,ho,ho',he,hu,hv,ht,ht',h₁,h₂⟩ := hy.many hl hw' hh
  exact ⟨y,p,q,u,v,hp,hq,ho,ho',he,hu,hv,hy.early,by omega,by omega,
    h₁.trans hy.low.symm,h₂.trans hy.low.symm,by rw [hy.low];exact hc,
    by rw [hy.low];exact hy.prev,by rw [hy.low];exact hy.cost⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.shared
#print axioms A211384Rounding.Shared.equalities
