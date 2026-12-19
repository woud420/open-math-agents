import A211384Track22MixedGap

/-!
# Square bounds at separated low indices for a fixed odd multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OddBand.cancel (h : OddBand n b (p*x)) (hx : 1<x) : Band n b x :=
  h.part (Nat.dvd_mul_left ..) hx

theorem mixed_seven (b : Nat) : OddSquare 7 14 b 1000 (b^4) := by
  intro n d y hy hd ht hl
  have := hy.low.2.1
  exact hy.before.fb_square ht hl (by omega) (hd.cancel (by omega)).2.2
    (hy.cancel (by omega)).2.2 hy.low.2.2

theorem mixed_eleven (b : Nat) : OddSquare 11 22 b 1000 (b^5) := by
  intro n d y hy hd ht hl
  have := hy.low.2.1
  exact hy.before.fb_eleven_square ht hl (by omega) (hd.cancel (by omega)).2.2
    (hy.cancel (by omega)).2.2 hy.low.2.2

theorem mixed_fixed (hi : 5≤p) (b : Nat) :
    ∃ u, OddSquare p (1000*(p*p)) b (p+1) u := by
  obtain ⟨k,m,hf⟩ := fix_plan hi
  refine ⟨b^(2*k+4),?_⟩
  intro n d y hy hd ht hl
  have hh := Nat.le_mul_of_pos_right p (by omega : 0<p)
  have := Nat.le_mul_of_pos_left d
    (Nat.mul_pos (by decide : 0<1000) (by omega : 0<p*p))
  exact hy.before.fo_stretch hf hl ht hy.low.2.1 (hd.cancel (by omega)).2.2
    hd.low.2.2 (hy.cancel (by omega)).2.2 hy.low.2.2

theorem AboveTwo.mixed_fixed_size (hg : AboveTwo) (hp : IsPrime p) (hi : 5≤p) (b c : Nat) :
    ∃ w, ∀ n x, OddBand n b (p*x) → OtherSpacing p (1000*(p*p)) x →
      a (p*x)≤c*modulus (p*x) → x<w := by
  obtain ⟨_,hh⟩ := mixed_fixed hi b
  exact hh.size hg hp (by omega) c

end A211384Rounding
#print axioms A211384Rounding.mixed_seven
#print axioms A211384Rounding.mixed_eleven
#print axioms A211384Rounding.mixed_fixed
#print axioms A211384Rounding.AboveTwo.mixed_fixed_size
