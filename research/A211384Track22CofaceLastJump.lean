import A211384Track22CofaceInnerJump

/-!
# The last preceding reset avoids all admissible middle odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem back_latest (hh : ∃ d, d<y ∧ x<d ∧ 2*a (d-1)<a d) :
    ∃ d, d<y ∧ x<d ∧ 2*a (d-1)<a d ∧
      ∀ i, i<y → x<i → 2*a (i-1)<a i → i≤d := by
  induction y with
  | zero => obtain ⟨_,h,_⟩ := hh;omega
  | succ y ih =>
    by_cases hy : x<y ∧ 2*a (y-1)<a y
    · exact ⟨y,by omega,hy.1,hy.2,fun _ hi _ _=>by omega⟩
    have he : ∀ i, i<y+1 → x<i → 2*a (i-1)<a i → i<y := by
      intro i hi hx hjump
      have hn : i≠y := by rintro rfl;exact hy ⟨hx,hjump⟩
      omega
    obtain ⟨i,hi,hx,hv⟩ := hh
    obtain ⟨d,hd,hl,hk,hg⟩ := ih ⟨i,he i hi hx hv,hx,hv⟩
    exact ⟨d,by omega,hl,hk,fun j hj hu hw=>hg j (he j hj hu hw) hu hw⟩

theorem Prior.tall_middle (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hn : p*(2*x)≤n) (ha : TallJump p (2*x))
    (hu : 0<u) (ho : ¬2∣u) (hh : p≤2*u)
    (hw : u*x≤d) (hd : u∣d) (he : d<p*x) :
    a d<7*K p (2*x) := by
  obtain ⟨v,rfl⟩ := hd
  have hv := Nat.mul_le_mul_right x hh
  rw [Nat.mul_assoc,Nat.mul_left_comm] at hv
  have hd' : v<2*x := Nat.lt_of_mul_lt_mul_left (by omega : u*v<u*(2*x))
  have hd₀ : x≤v := Nat.le_of_mul_le_mul_left hw hu
  apply h.tall_offset_small hp (by omega) hn ha (by omega) hd' hu (by decide : 0<2) (.inl ho)
    (by omega)
  rw [Nat.mul_left_comm,Nat.mul_left_comm p]
  omega

theorem Prior.tall_last_jump (h : Prior n) (hp : IsPrime p) (hl : 5≤p) (hx : 1<x)
    (hn : p*(2*x)≤n) (ha : TallJump p (2*x)) (hm : 2≤multiplier (p*x))
    (hb : 7*2^(p-2)*K p (2*x)≤a (p*x)) :
    ∃ d, backPoint p x<d ∧ d<p*x ∧ 2*a (d-1)<a d ∧ a d=modulus d ∧
      7*K p (2*x)<a d ∧ a (p*x)≤2^(p*x-d)*a d ∧
      ∀ u, 0<u → ¬2∣u → u<p → p≤2*u → u*x≤d → ¬u∣d := by
  obtain ⟨hd,_,hi,hu⟩ := back_room hl hx
  have ht : 1<backPoint p x := Nat.lt_of_lt_of_le (by omega : 1<backBase p x)
    (Nat.le_mul_of_pos_left _ (by omega : 0<p-2))
  obtain ⟨j,hj,hl',hk,_⟩ := h.tall_inner_jump hp hl hx hn ha hm hb
  have hj' : ∃ d, d<p*x ∧ backPoint p x<d ∧ 2*a (d-1)<a d := ⟨j,hl',hj,hk⟩
  obtain ⟨d,he,hv,hk',hg⟩ := back_latest hj'
  have hd' : a (p*x)≤2^(p*x-d)*a d := by
    apply no_jump_pow (Nat.le_of_lt he)
    intro i hd' hi'
    by_cases hy : i=p*x
    · subst i
      exact back_smooth (by omega) hm
    exact Nat.le_of_not_gt fun hf=>Nat.not_le_of_lt hd' (hg _ (by omega) (by omega) hf)
  have hy : 7*K p (2*x)<a d := by
    have ht' := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : p*x-d<p-2)
    have hz := Nat.lt_of_le_of_lt (Nat.le_trans hb hd')
      (Nat.mul_lt_mul_of_pos_right ht' (positive (by omega : 0<d)))
    rw [Nat.mul_comm 7, Nat.mul_assoc] at hz
    exact Nat.lt_of_mul_lt_mul_left hz
  exact ⟨d,hv,he,hk',reset_large (by omega) hk',hy,hd',
    fun _ hw ho _ h₂ h₃ h₄=>Nat.lt_asymm hy (h.tall_middle hp hx hn ha hw ho h₂ h₃ h₄ he)⟩

end A211384Rounding
#print axioms A211384Rounding.back_latest
#print axioms A211384Rounding.Prior.tall_middle
#print axioms A211384Rounding.Prior.tall_last_jump
