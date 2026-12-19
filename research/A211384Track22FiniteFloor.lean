import A211384Track22MixedFloor
import A211384Track22FiniteWindow

/-!
# Exact earlier doubling quotients at an odd composite and a prime factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_many_early (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, t≤y ∧ y≤x ∧ ¬2∣y ∧ y%3=1 ∧ Q 2 y≤b ∧ b<Q 2 (y-1) ∧ a y≤b*modulus y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.many_early b t
  refine ⟨u,?_⟩
  intro n x h hx hn
  have := hu _ h
  omega

theorem finite_floor_binary (b t : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → w≤q*z →
      ∃ u c y p, u≤w ∧ OddFloor (2*q*z) b t u c y ∧ Factor y p ∧ u+b+t<p ∧
        Q 2 p=c ∧ Q 2 (p-1)=c ∧ a (2*p)=a (2*p-2)+c ∧ 3∣c := by
  rcases above_or_bounded with hg|⟨w,hw⟩
  · obtain ⟨v,hv⟩ := hg.odd_floor b t
    obtain ⟨w,hw⟩ := hg.triples.offset_binary_early b v
    refine ⟨w+v,?_⟩
    intro q z h hl hn
    obtain ⟨x,hx,hi,hq⟩ := hw q z h hl (by omega)
    obtain ⟨u,c,y,hu,hy,p,hp,hh⟩ := hv _ x h.before hx (by rw [Nat.mul_assoc];omega) hq
    exact ⟨u,c,y,p,by omega,hy,hp,hh,hy.prime_interval hp (by omega) (by omega)⟩
  refine ⟨w+1,?_⟩
  intro q z h _ hx
  have := hw _ h.before
  rw [Nat.mul_assoc] at this
  omega

theorem finite_repeat_jump (b c : Nat) :
    ∃ w, ∀ n x p, OddBand n b x → IsPrime p → p^2∣x → w≤p →
      p%192=127 ∧ OffsetEven n b (p+1) ∧ OffsetEven n b (3*(p+1)) ∧
        c*b<Q 2 (2*p+1) ∧ c*a (2*p+1)<a (2*(p+1)) ∧ a (2*(p+1))=modulus (2*(p+1)) ∧
        ∀ r, IsPrime r → r≠2 → r∣p+1 → 37≤r := by
  rcases above_or_bounded with hg|⟨w,hw⟩
  · obtain ⟨v,hv⟩ := hg.repeat_jump b c
    obtain ⟨w,hw⟩ := hg.repeat_least b
    refine ⟨w+v,?_⟩
    intro n x p h hp hd hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hv _ _ _ h hp hd (by omega)
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hw _ _ _ h hp hd (by omega)⟩
  refine ⟨w,?_⟩
  intro n x p h hp hd hx
  have := hw _ h.before
  have := h.low.2.1
  have := Nat.le_of_dvd (by have := h.low.1;omega : 0<x) hd
  have := Nat.pow_le_pow_of_le hp.large (by decide : 1≤2)
  rw [Nat.pow_one] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_many_early
#print axioms A211384Rounding.finite_floor_binary
#print axioms A211384Rounding.finite_repeat_jump
