import A211384Track22OffsetLEvenCount

/-!
# A large two-step jump at a prime deletion of an even reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.offset_even_size (hg : AboveTwo) (b D : Nat) (hp : 0<D) :
    ∃ w, ∀ n x, OffsetEven n b x → Links 2 x D →
      a (2*x)≤b*modulus (2*x) → x<w := by
  obtain ⟨u,hu⟩ := hg.offset_even_count b D hp
  obtain ⟨v,hv⟩ := hg.offset_even_high b (b*D^u)
  let B := b*a (2*v)
  obtain ⟨w,hw⟩ := hg.offset_even_high b (B*D^u)
  obtain ⟨t,ht⟩ := hg.offset_even_high b (b+B)
  refine ⟨v*w+t+1,?_⟩
  intro n x h hh hm
  obtain ⟨l,ho,hl⟩ := removals (p:=2) h.pos
  have he := deletion_bound twoPrime h.pos hl hm
  have ha : ∀ y∈l, Removed 2 x y := fun y hy => (hl y).mp hy
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at he
    have : x<t := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt (ht n x h j) (by omega)
    omega
  | cons d l =>
    have hn := hu n x d l h hh ho ha he
    have hd := ha d (.head _)
    have hj := Nat.le_trans (head_cost (by decide) hh h.pos ho ha he)
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp hn))
    have h₁ : d<v := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt (hv n d (h.removed hd).1 j) hj
    have h₂ := bounded_transfer (p:=2) (Nat.pos_of_dvd_of_pos hd.dvd h.pos)
      (Nat.le_of_lt h₁)
    rw [fee_cons,←Nat.mul_assoc] at he
    have hh' : Q 2 x≤B*fee 2 l :=
      Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂))
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one] at hh'
      have : x<t := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt (ht n x h j) (by omega)
      omega
    | cons y l =>
      obtain ⟨hl',ho'⟩ := List.pairwise_cons.mp ho
      have ha' := (List.forall_mem_cons.mp ha).2
      have hy := head_cost (by decide) hh h.pos ho' ha' hh'
      rw [List.length_cons] at hn
      have he' := Nat.le_trans hy (Nat.mul_le_mul_left B
        (Nat.pow_le_pow_right hp (by omega : l.length+1≤u)))
      have h₃ : y<w := Nat.lt_of_not_ge fun j => Nat.not_le_of_lt
        (hw n y (h.removed (ha' y (.head _))).1 j) he'
      have := Nat.le_trans (hd.product (ha' y (.head _)) h.pos (hl' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt h₁) (Nat.le_of_lt h₃))
      omega

theorem AboveTwo.offset_even_jump (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → w≤x → ¬5∣x →
      (¬∃ p q k, IsPrime p ∧ IsPrime q ∧ k≤5 ∧ x=p*(q*k)) →
      a (2*x)≤b*modulus (2*x) →
      ∃ d, Removed 2 x d ∧ 20≤d ∧ b*a (2*d-2)<a (2*d) := by
  obtain ⟨D,hD,hu⟩ := hg.offset_even_links b
  obtain ⟨w,hw⟩ := hg.offset_even_size b D hD
  refine ⟨w,?_⟩
  intro n x h hx he hh hm
  apply Classical.byContradiction
  intro hf
  have hl := hu n x h he hh (fun d hd hv => Nat.le_of_not_lt fun ht => hf ⟨d,hd,hv,ht⟩)
  exact Nat.not_lt_of_le hx (hw n x h hl hm)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_even_size
#print axioms A211384Rounding.AboveTwo.offset_even_jump
