import A211384Track22OffsetLSevHead

/-!
# Bounding the first deletion index at seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.seventeen_head (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x d l u, SeventeenTrial n b x u → (d::l).Pairwise (· < ·) →
      (∀ y∈d::l, Removed 17 x y) → Q 17 x≤c*fee 17 (d::l) → d<w := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := b+c+2
  obtain ⟨i,hi⟩ := hg.quotients (by decide : 3≤17) (B^(20*t+1))
  obtain ⟨j,hj⟩ := hg.fo_separate B (20*t+1)
  refine ⟨i+j+20,?_⟩
  intro n x d l u h ho hl hm
  apply Nat.lt_of_not_ge
  intro hd
  have hh := ht n 17 x h.band (d::l) ho hl
  rcases h.head_bound ho hl hm hh with he|⟨y,hy,hv,hk⟩
  · exact Nat.not_le_of_lt (hi d (by omega)) he
  have hd' := hl d (.head _)
  have h₁ := h.split hd' hy hv
  have h₂ := (h.low (.inl hd')).1
  obtain ⟨h₃,h₄,h₅⟩ := h.low (.inl hy)
  exact Nat.not_le_of_lt (hj n 17 d y h.band.before seventeenPrime (by decide)
    (by omega) (by omega) (by omega) (by omega) (by unfold B;omega) (by unfold B;omega)
    (by unfold B;omega)) hk

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.seventeen_head
