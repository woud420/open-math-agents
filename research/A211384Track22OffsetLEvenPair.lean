import A211384Track22OffsetLEvenTriple

/-!
# An arbitrary even reset away from five forces a large jump at some odd prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Removed.offset_pair_gap (hd : Removed 2 x d) (hy : Removed 2 x y)
    (hx : 0<x) (hl : d<y) : d+2≤y := by
  obtain ⟨r,s,u,hr,hs,ho,ho',hp,hd',hy',_⟩ := hd.common hy hx hl
  have hr' := hr.large
  have hs' := hs.large
  have h₀ := odd_prime_not_even hr (by omega)
  have h₁ := odd_prime_not_even hs (by omega)
  have h₂ : r<s := Nat.lt_of_mul_lt_mul_right (by rwa [←hd',←hy'] : r*u<s*u)
  have h₃ := Nat.mul_le_mul_right u (by omega : r+2≤s)
  rw [Nat.add_mul] at h₃
  omega

theorem AboveTwo.offset_even_pair (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x d y, OffsetEven n b x → ¬5∣x → Removed 2 x d → Removed 2 x y →
      d<y → (20≤y → OffsetRise b y) →
      Q 2 x≤b*(Q 2 d*Q 2 y) → x<w := by
  obtain ⟨u,hu⟩ := hg.even_low_gap b
  let v := u+21
  obtain ⟨w,hw⟩ := hg.offset_even_high b (b^6*a (2*v))
  refine ⟨v*(w+v)+1,?_⟩
  intro n x d y h he hd hy hl hs hm
  obtain ⟨hy',hn⟩ := h.removed hy
  obtain ⟨hd',_⟩ := h.removed hd
  have hi := hd.offset_pair_gap hy h.pos hl
  have ht : y≤w+v := by
    by_cases hh : 20≤y
    · have ha := h.top hy hh (hs hh) he
      have hb := square_cancel (q_pos (by decide : 0<2) hy'.pos) ha hm
      rw [←Nat.pow_succ] at hb
      have hd'' : d<v := by
        unfold v
        apply Nat.lt_of_not_ge
        intro hh'
        exact Nat.not_le_of_lt (hu n d y h.before (by omega) hi hn hd'.low hy'.low (hs hh)) hb
      have hg' := Nat.le_trans hb (Nat.mul_le_mul_left _ (bounded_transfer
        (p:=2) hd'.pos (Nat.le_of_lt hd'')))
      exact Nat.le_of_not_lt fun hx => Nat.not_le_of_lt (hw n y hy' (by omega)) hg'
    unfold v
    omega
  have hd'' : d≤v := by
    unfold v
    apply Nat.le_of_not_lt
    intro hh
    have ha := h.top hy (by omega) (hs (by omega)) he
    have hb := square_cancel (q_pos (by decide : 0<2) hy'.pos) ha hm
    rw [←Nat.pow_succ] at hb
    exact Nat.not_le_of_lt (hu n d y h.before (by omega) hi hn hd'.low hy'.low (hs (by omega))) hb
  exact Nat.lt_succ_of_le (Nat.le_trans (hd.product hy h.pos hl) (Nat.mul_le_mul hd'' ht))

theorem AboveTwo.offset_even_not_five (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → w≤x → ¬5∣x →
      a (2*x)≤b*modulus (2*x) →
      ∃ d, Removed 2 x d ∧ 20≤d ∧ b*a (2*d-2)<a (2*d) := by
  obtain ⟨D,hD,hu⟩ := hg.offset_even_triple b
  obtain ⟨w,hw⟩ := hg.offset_even_size b D hD
  obtain ⟨v,hv⟩ := hg.offset_even_pair b
  obtain ⟨u,hb⟩ := hg.distinct b
  refine ⟨u+v+w+1,?_⟩
  intro n x h hx he hm
  apply Classical.byContradiction
  intro hf
  have hs : ∀ d, Removed 2 x d → 20≤d → OffsetRise b d :=
    fun d hd hv => Nat.le_of_not_lt fun ht => hf ⟨d,hd,hv,ht⟩
  obtain ⟨l,ho,hl⟩ := removals (p:=2) h.pos
  have hh := deletion_bound twoPrime h.pos hl hm
  obtain ⟨p,q,hp,hq,ho',ho'',hn,⟨i,hi⟩,⟨j,hj⟩⟩ :=
    drop_two (hb n _ h.before (by omega) (by have := h.below;omega) h.low hm)
  have h₁ := (hl i).mpr ⟨p,hp,ho',hi⟩
  have h₂ := (hl j).mpr ⟨q,hq,ho'',hj⟩
  have h₃ : i≠j := by
    intro ht
    subst j
    exact hn (Nat.mul_right_cancel (Nat.pos_of_mul_pos_left (hi ▸ h.pos : 0<p*i))
      (hi.symm.trans hj))
  rcases l with _|⟨d,_|⟨y,_|⟨z,l⟩⟩⟩
  · contradiction
  · simp at h₁ h₂;omega
  · simp only [fee_cons,fee_nil,Nat.mul_one] at hh
    exact Nat.not_lt_of_ge (show v≤x by omega)
      (hv n x d y h he ((hl d).mp (by simp)) ((hl y).mp (by simp))
        ((List.pairwise_cons.mp ho).1 y (by simp)) (hs y ((hl y).mp (by simp))) hh)
  have ha : OffsetTriple x := ⟨d,y,z,(hl d).mp (by simp),(hl y).mp (by simp),
    (hl z).mp (by simp),(List.pairwise_cons.mp ho).1 y (by simp),
    (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 z (by simp)⟩
  exact Nat.not_lt_of_ge (show w≤x by omega) (hw n x h (hu n _ h he ha hs) hm)

end A211384Rounding
#print axioms A211384Rounding.Removed.offset_pair_gap
#print axioms A211384Rounding.AboveTwo.offset_even_pair
#print axioms A211384Rounding.AboveTwo.offset_even_not_five
