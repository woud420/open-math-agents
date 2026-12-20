import A211384Track22CofaceFrontLimit

/-!
# A second reset within p minus three positions of the earlier multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem no_jump_pow (hy : x≤y)
    (h : ∀ d, x<d → d≤y → a d≤2*a (d-1)) :
    a y≤2^(y-x)*a x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hy
  induction k with
  | zero => simp
  | succ k ih =>
    have hf := h (x+k+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hf
    have ht := ih (by omega) (fun d hd he=>h d hd (by omega))
    rw [Nat.add_sub_cancel_left,Nat.pow_succ',Nat.mul_assoc]
    rw [Nat.add_sub_cancel_left] at ht
    exact Nat.le_trans hf (Nat.mul_le_mul_left _ ht)

theorem Prior.tall_inner_jump (h : Prior n) (hp : IsPrime p) (hl : 5≤p) (hx : 1<x)
    (hn : p*(2*x)≤n) (ha : TallJump p (2*x)) (hm : 2≤multiplier (p*x))
    (hb : 7*2^(p-2)*K p (2*x)≤a (p*x)) :
    ∃ d, backPoint p x<d ∧ d<p*x ∧ 2*a (d-1)<a d ∧ a d=modulus d := by
  obtain ⟨hd,_,hi,hu⟩ := back_room hl hx
  have ht : 1<backPoint p x := Nat.lt_of_lt_of_le (by omega : 1<backBase p x)
    (Nat.le_mul_of_pos_left _ (by omega : 0<p-2))
  have hv := (h.tall_back hp hl hx hn ha).2
  apply Classical.byContradiction
  intro hno
  have he : a (p*x)≤2^(p*x-backPoint p x)*a (backPoint p x) := by
    apply no_jump_pow (Nat.le_of_lt hi)
    intro d hd he
    by_cases hy : d=p*x
    · subst d
      exact back_smooth (by omega) hm
    exact Nat.le_of_not_gt (fun hg=>hno ⟨d,hd,by omega,hg,reset_large (by omega) hg⟩)
  have hw := Nat.pow_le_pow_right (by decide : 0<2) (by omega : p*x-backPoint p x≤p-2)
  have hi' := Nat.lt_of_le_of_lt he (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hw)
    (Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (by decide : 0<2))))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hi'
  exact Nat.not_le_of_lt hi' hb

end A211384Rounding
#print axioms A211384Rounding.no_jump_pow
#print axioms A211384Rounding.Prior.tall_inner_jump
