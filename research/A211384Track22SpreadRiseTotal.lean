import A211384Track22SpreadRiseOdd

/-!
# Arbitrarily large exact jumps at an odd index congruent to one modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.rise_large (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, t≤y ∧ y≤x ∧ ¬2∣y ∧ y%3=1 ∧ Q 2 y≤C^7*b ∧
        a y=modulus y ∧ C*a (y-1)<a y := by
  obtain ⟨u,hu⟩ := hg.rise_odd_rule (C^6*b) t C hC
  obtain ⟨v,hv⟩ := hg.odd_small (C^6*b) 1
  obtain ⟨w,hw⟩ := hg.offset_large_odd hC b (t+u+v+3)
  refine ⟨w,?_⟩
  intro n x h hx hn hc
  obtain ⟨y,hy,hl,ho,hq,hm,hj⟩ := hw _ _ h hx hn hc
  have hh : OddBand (2*x+1) (C^6*b) y :=
    ⟨fun p q z hp hz hi=>h p q z hp hz (by omega),⟨by omega,by omega,hq⟩,ho⟩
  have h₀ : ¬3∣y := fun hd=>by
    have := hv _ _ h (by omega) (by omega) ho (.inl hd) hq
    omega
  have he : C^7*b=C*(C^6*b) := by rw [show 7=6+1 by decide,Nat.pow_succ',Nat.mul_assoc]
  apply Classical.byContradiction
  intro hf
  have hs : NoOneRise (2*x+1) (C*(C^6*b)) t C :=
    fun i hi hi' ho' hr hq' hm' hj'=>hf ⟨i,hi,by omega,ho',hr,by rwa [he],hm',hj'⟩
  have := hu _ _ hs hh (by omega)
  exact hf ⟨y,by omega,hl,ho,by omega,Nat.le_trans hq
    (by rw [he];exact Nat.le_mul_of_pos_left _ (by omega)),hm,hj⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.rise_large
