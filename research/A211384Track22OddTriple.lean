import A211384Track22ThreeAll

/-!
# Every sufficiently large low odd multiple of three has a low predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.odd_triple_bound (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → 3∣y → Q 2 y≤b →
      c*modulus y<a y := by
  obtain ⟨t,ht⟩ := hg.three_all (b+c)
  refine ⟨3*t,?_⟩
  rintro n _ h hy hn ho ⟨x,rfl⟩ hc
  apply Nat.lt_of_not_ge
  intro hm
  have hh : LowThree n (b+c) x := ⟨h,by omega,hn,by omega⟩
  have := ht n x hh (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))
  omega

theorem AboveTwo.odd_predecessor (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → 3∣y → Q 2 y≤b →
      Q 2 (y-1)≤Q 2 y := by
  obtain ⟨t,ht⟩ := hg.odd_triple_bound b (b+1)
  refine ⟨t+3,?_⟩
  intro n y h hy hn ho hd hc
  apply Nat.le_of_not_lt
  intro he
  have := ht n y h (by omega) hn ho hd hc
  have hh := Nat.mul_le_mul_right (modulus y) (Nat.add_le_add_right hc 1)
  have := priced_step (by omega) (Nat.le_refl (Q 2 y)) he
  omega

theorem AboveTwo.near_restricted (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-4<y ∧ y≤x ∧ Q 2 y≤b ∧ b<Q 2 (y-1) ∧ a y≤b*modulus y ∧
        ThreeDistinct y ∧ (2∣y ∨ ¬3∣y) := by
  obtain ⟨u,hu⟩ := hg.near_distinct b
  obtain ⟨v,hv⟩ := hg.odd_predecessor b
  refine ⟨u+v+4,?_⟩
  intro n x h hx hn hc
  obtain ⟨y,hy,hl,hh,he,hm,hd⟩ := hu n x h (by omega) hn hc
  refine ⟨y,hy,hl,hh,he,hm,hd,?_⟩
  by_cases ho : 2∣y
  · exact .inl ho
  right
  intro ht
  have := hv n y h (by omega) (by omega) ho ht hh
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.odd_triple_bound
#print axioms A211384Rounding.AboveTwo.odd_predecessor
#print axioms A211384Rounding.AboveTwo.near_restricted
