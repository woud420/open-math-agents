import A211384Track22FiveLinks

/-!
# Every odd multiple of three or five with bounded doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.five_all (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, LowFive n b x → a (5*x)≤b*modulus (5*x) → x<w := by
  obtain ⟨D,hp,hc⟩ := hg.five_links b
  obtain ⟨w,hw⟩ := hg.deletion_size fivePrime (by decide) b D hp
  exact ⟨w,fun n x h => hw x (all_links h.pos fun d hd => hc n d (h.part hd))⟩

theorem AboveTwo.odd_small (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → (3∣y ∨ 5∣y) → Q 2 y≤b →
      c*modulus y<a y := by
  obtain ⟨u,hu⟩ := hg.odd_triple_bound b c
  obtain ⟨t,ht⟩ := hg.five_all (b+c)
  refine ⟨u+5*t,?_⟩
  intro n y h hy hn ho hd hc
  by_cases hf : 3∣y
  · exact hu n y h (by omega) hn ho hf hc
  obtain ⟨x,rfl⟩ := hd.resolve_left hf
  apply Nat.lt_of_not_ge
  intro hm
  have hh : LowFive n (b+c) x := ⟨h,by omega,by omega,hn,by omega⟩
  have := ht n x hh (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))
  omega

theorem AboveTwo.odd_small_back (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → (3∣y ∨ 5∣y) → Q 2 y≤b →
      Q 2 (y-1)≤Q 2 y := by
  obtain ⟨t,ht⟩ := hg.odd_small b (b+1)
  refine ⟨t+3,?_⟩
  intro n y h hy hn ho hd hc
  apply Nat.le_of_not_lt
  intro he
  have := ht n y h (by omega) hn ho hd hc
  have hh := Nat.mul_le_mul_right (modulus y) (Nat.add_le_add_right hc 1)
  have := priced_step (by omega) (Nat.le_refl (Q 2 y)) he
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.five_all
#print axioms A211384Rounding.AboveTwo.odd_small
#print axioms A211384Rounding.AboveTwo.odd_small_back
