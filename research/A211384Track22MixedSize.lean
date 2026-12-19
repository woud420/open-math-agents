import A211384Track22MixedHead

/-!
# Excluding a second large deletion when the first one is bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.seven_head (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x d l, SevenList n b x → (d::l).Pairwise (· < ·) →
      (∀ y∈d::l, Removed 7 x y) → Q 7 x≤c*fee 7 (d::l) → d<w := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := b+c+2
  obtain ⟨i,hi⟩ := hg.quotients (by decide : 3≤7) (B^(14*t+1))
  obtain ⟨j,hj⟩ := hg.fo_separate B (14*t+1)
  refine ⟨i+j+10,?_⟩
  intro n x d l h ho hl hm
  apply Nat.lt_of_not_ge
  intro hd
  have hh := ht n 7 x h.band (d::l) ho hl
  rcases h.head_bound ho hl hm hh with he|⟨y,hy,hv,hk⟩
  · exact Nat.not_le_of_lt (hi d (by omega)) he
  have hd' := hl d (.head _)
  have h₁ := h.split hd' hy hv
  have h₂ := (h.low (.inl hd')).1
  obtain ⟨h₃,h₄,h₅⟩ := h.low (.inl hy)
  exact Nat.not_le_of_lt (hj n 7 d y h.band.before sevenPrime (by decide)
    (by omega) (by omega) (by omega) (by omega) (by unfold B;omega) (by unfold B;omega)
    (by unfold B;omega)) hk

theorem AboveTwo.seven_price (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x l, SevenList n b x → l.Pairwise (· < ·) →
      (∀ y∈l, Removed 7 x y) → Q 7 x≤c*fee 7 l → x<w := by
  obtain ⟨i,hi⟩ := hg.quotients (by decide : 3≤7) c
  obtain ⟨u,hu⟩ := hg.seven_head b c
  let C := c*a (7*u)
  obtain ⟨j,hj⟩ := hg.quotients (by decide : 3≤7) C
  obtain ⟨v,hv⟩ := hg.seven_head b C
  refine ⟨i+j+u*v+1,?_⟩
  intro n x l h ho hl hm
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hm
    have : x<i := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hi x he) hm
    omega
  | cons d l =>
    have hd := hu n x d l h ho hl hm
    obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp ho
    obtain ⟨hd',hk⟩ := List.forall_mem_cons.mp hl
    have he := bounded_transfer (p:=7) (Nat.pos_of_dvd_of_pos hd'.dvd h.pos) (Nat.le_of_lt hd)
    rw [fee_cons,←Nat.mul_assoc] at hm
    have hm' : Q 7 x≤C*fee 7 l :=
      Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one] at hm'
      have : x<j := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hj x he) hm'
      omega
    | cons y l =>
      have hy := hv n x y l h hj' hk hm'
      have := Nat.le_trans (hd'.product (hk y (.head _)) h.pos (hi' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hy))
      omega

theorem AboveTwo.mixed_seven (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 7∣y → c*modulus y<a y := by
  obtain ⟨u,hu⟩ := hg.seven_set b c
  obtain ⟨v,hv⟩ := hg.seven_price b c
  refine ⟨7*(u+v),?_⟩
  rintro n _ h hy ⟨x,rfl⟩
  apply Nat.lt_of_not_ge
  intro hm
  have hs := hu n x h (by omega) hm
  obtain ⟨l,ho,hl⟩ := removals (p:=7) hs.pos
  have := hv n x l ⟨hs,h⟩ ho (fun y hh => (hl y).mp hh) (deletion_bound sevenPrime hs.pos hl hm)
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.seven_head
#print axioms A211384Rounding.AboveTwo.seven_price
#print axioms A211384Rounding.AboveTwo.mixed_seven
