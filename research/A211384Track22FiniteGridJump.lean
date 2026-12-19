import A211384Track22FiniteGridTriple
import A211384Track22FiniteEndThirdSquarefree
import A211384Track22InterpPackThirtySeven

/-!
# A three-prime test for an earlier composite
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.grid_three_alternative (h : Peak 2 q (r*(s*(t*x)))) (hr : IsPrime r)
    (hs : IsPrime s) (ht : IsPrime t) (hi : r<s) (hj : s<t) (hx : 0<x)
    (hc : ThreePrimesOnly r s t x) (hz : 26≤(r*(s*(t*x))))
    (hg : x=1 ∨ (r≠2 ∨ s≠3 ∨ t≠5) ∧ (r≠3 ∨ s≠5 ∨ t≠7))
    (ha : (test 2 q (r*(s*(t*x)))).oneSided (a ((r*(s*(t*x)))-1)+2))
    (hf : (test 2 q (r*(s*(t*x)))).fits (a ((r*(s*(t*x)))-1)+2)) :
    JumpAlternative 2 q (r*(s*(t*x))) ∧ 6*Q 2 (r*(s*(t*x)))≤a ((r*(s*(t*x)))-1) := by
  rcases hg with rfl|⟨hu,hv⟩
  · rw [Nat.mul_one] at h hz ha hf ⊢
    exact h.end_binary_squarefree hr hs ht hi hj hz ha hf
  have hq := h.pair.right.large
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<(r*(s*(t*x))))
  obtain ⟨he,hm,_⟩ := h.step_resets (by omega) (by omega) ha hf
  have hy := h.before.grid_three_bound hr hs ht hx hc he hm hn
    (grid_three hr hs ht hi hj hu hv)
  have hl := hr.large
  have hw := Nat.mul_le_mul (by omega : 3≤s) (by omega : 2≤2*x)
  have hw' : 6≤a (s*(2*x)) :=
    Nat.le_trans (by decide : 6≤a (3*2)) (term_mono hw)
  have hd := Nat.le_trans (Nat.mul_le_mul_left _ hw') hy
  rw [Nat.mul_comm _ 6] at hd
  have hb : G 2 q (r*(s*(t*x)))≤Q 2 (r*(s*(t*x))) := Nat.le_of_dvd
    (q_pos (by decide) (by omega)) (Nat.gcd_dvd_left ..)
  exact ⟨h.binary_alternative hz ha hf (by omega),hd⟩

theorem Peak.earlier_grid_three (h : Peak 2 q (r*(s*(t*x)))) (hr : IsPrime r)
    (hs : IsPrime s) (ht : IsPrime t) (hi : r<s) (hj : s<t) (hx : 0<x)
    (hc : ThreePrimesOnly r s t x) (hz : 26≤(r*(s*(t*x))))
    (hg : x=1 ∨ (r≠2 ∨ s≠3 ∨ t≠5) ∧ (r≠3 ∨ s≠5 ∨ t≠7))
    (ha : (test 2 q (r*(s*(t*x)))).oneSided (a ((r*(s*(t*x)))-1)+2))
    (he : ¬JumpAlternative 2 q (r*(s*(t*x))) ∨ a ((r*(s*(t*x)))-1)<6*Q 2 (r*(s*(t*x)))) :
    FailedComposite 2 q (r*(s*(t*x))) ∧ Earlier (2*q*(r*(s*(t*x)))) := by
  refine h.test_descent hz ?_ ?_
  · intro hp
    have ht' := Nat.le_mul_of_pos_right t hx
    have hl := ht.large
    have hv := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right s (by omega : 0<t*x))
    exact Nat.not_prime_mul (Ne.symm (Nat.ne_of_lt hr.large)) (Ne.symm (Nat.ne_of_lt hv)) hp
  intro hf
  have hh := h.grid_three_alternative hr hs ht hi hj hx hc hz hg ha hf
  exact he.elim (fun hb=>hb hh.1) (Nat.not_lt_of_ge hh.2)

end A211384Rounding
#print axioms A211384Rounding.Peak.grid_three_alternative
#print axioms A211384Rounding.Peak.earlier_grid_three
