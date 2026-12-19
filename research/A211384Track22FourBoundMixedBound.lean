import A211384Track22FourBoundMixedHead

/-!
# A bounded first deletion at any large thirteenfold reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.thirteen_head (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x d l u, ThirteenTrial n b x u → (d::l).Pairwise (· < ·) →
      (∀ y∈d::l, Removed 13 x y) → Q 13 x≤c*fee 13 (d::l) → d<w := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := b+c+2
  obtain ⟨i,hi⟩ := hg.quotients (by decide : 3≤13) (B^(17*t+1))
  obtain ⟨j,hj⟩ := hg.fo_separate B (17*t+1)
  refine ⟨i+j+20,?_⟩
  intro n x d l u h ho hl hm
  apply Nat.lt_of_not_ge
  intro hd
  have hh := ht n 13 x h.band (d::l) ho hl
  rcases h.head_bound ho hl hm hh with he|⟨y,hy,hv,hk⟩
  · exact Nat.not_le_of_lt (hi d (by omega)) he
  have hd' := hl d (.head _)
  have h₁ := h.split hd' hy hv
  have h₂ := (h.low (.inl hd')).1
  obtain ⟨h₃,h₄,h₅⟩ := h.low (.inl hy)
  exact Nat.not_le_of_lt (hj n 13 d y h.band.before thirteenPrime (by decide)
    (by omega) (by omega) (by omega) (by omega) (by unfold B;omega) (by unfold B;omega)
    (by unfold B;omega)) hk


theorem AboveTwo.thirteen_short (hg : AboveTwo) (b c : Nat) :
    ∃ t, ∀ n x, OddBand n b (13*x) → t≤x → a (13*x)≤c*modulus (13*x) →
      ∃ d, Removed 13 x d ∧ d≤t := by
  obtain ⟨u,hu⟩ := hg.fb_mixed_trial b c
  obtain ⟨v,hv⟩ := hg.thirteen_head b c
  obtain ⟨i,hi⟩ := hg.quotients (by decide : 3≤13) c
  refine ⟨u+v+i+1,?_⟩
  intro n x h hx hm
  apply Classical.byContradiction
  intro hh
  obtain ⟨w,hw⟩ := hu n x h (by omega) hm (.inl (fun d hd =>
    Nat.le_of_not_lt fun hs => hh ⟨d,hd,by omega⟩))
  obtain ⟨l,ho,hl⟩ := removals (p:=13) hw.pos
  have ha := deletion_bound thirteenPrime hw.pos hl hm
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at ha
    exact Nat.not_le_of_lt (hi x (by omega)) ha
  | cons d l =>
    have := hv _ _ _ _ _ hw ho (fun y hh => (hl y).mp hh) ha
    exact hh ⟨d,(hl d).mp (.head _),by omega⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.thirteen_head
#print axioms A211384Rounding.AboveTwo.thirteen_short
