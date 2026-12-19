import A211384Track22OffsetLEvenJump
import A211384Track22OffsetLPeriodicRough

/-!
# An unbounded family of even resets would contain arbitrarily long chains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- The final odd-index obstruction. -/
def OffsetOddStop (b c t : Nat) : Prop :=
  ∀ n x, Prior n → t≤x → 2*x<n → ¬2∣x → Q 2 x≤b →
    a x=modulus x → c*a (x-1)<a x → False

/-- Local absence of the obstruction up to the same prefix. -/
def OffsetNoOdd (n b c t : Nat) : Prop :=
  ∀ x, t≤x → 2*x<n → ¬2∣x → Q 2 x≤b →
    a x=modulus x → c*a (x-1)<a x → False

theorem OffsetNoOdd.weaken (h : OffsetNoOdd n b c t) (hk : k≤b) :
    OffsetNoOdd n k c t := fun x hx hn ho hq =>
  h x hx hn ho (Nat.le_trans hq hk)

def OffsetEvenStop (b t : Nat) : Prop :=
  ∀ n x, OffsetEven n b x → t≤x → a (2*x)≤b*modulus (2*x) → False

def OffsetEvenReset (n b x : Nat) := OffsetEven n b x ∧ a (2*x)≤b*modulus (2*x)

theorem AboveTwo.offset_reset_child (hg : AboveTwo) (b c t k : Nat) :
    ∃ w, ∀ n x, OffsetNoOdd n b c t → OffsetEvenReset n b x → w≤x →
      ∃ d, Removed 2 x d ∧ k≤d ∧ OffsetEvenReset n b d := by
  obtain ⟨w,hw⟩ := hg.offset_even_or_odd b c (k+t+3)
  refine ⟨w,?_⟩
  intro n x hs h hx
  obtain ⟨d,hd,ht,ha⟩ := hw n x h.1 hx h.2
  obtain ⟨hh,hn⟩ := h.1.removed hd
  rcases ha with hm|⟨hb,hl,hm⟩
  · exact ⟨d,hd,by omega,hh,hm⟩
  exact False.elim (hs _ (by omega) (by omega) (by omega) hb hm
    (by rw [show 2*d-1-1=2*d-2 by omega];exact hl))

theorem AboveTwo.offset_reset_floor (hg : AboveTwo) (b c t k : Nat) :
    ∃ w, ∀ n x, OffsetNoOdd n b c t → OffsetEvenReset n b x → k≤x → ∃ d, k≤d ∧ d≤w ∧ d∣x := by
  obtain ⟨w,hw⟩ := hg.offset_reset_child b c t k
  refine ⟨w,?_⟩
  intro n x hs h hx
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x≤w
    · exact ⟨x,hx,hh,Nat.dvd_refl _⟩
    obtain ⟨d,hd,ht,h₁⟩ := hw n x hs h (by omega)
    obtain ⟨u,hu,hu',he⟩ := ih d (hd.lt h.1.pos) h₁ ht
    exact ⟨u,hu,hu',Nat.dvd_trans he hd.dvd⟩

/-- A reset high enough to descend k times has a chain of k proper divisors. -/
theorem AboveTwo.offset_reset_chain (hg : AboveTwo) (b c t k : Nat) :
    ∃ w, ∀ n x, OffsetNoOdd n b c t → OffsetEvenReset n b x → w≤x →
      ∃ f : Nat → Nat, f 0=x ∧ (∀ i, i≤k → 0<f i ∧ f i∣x) ∧
      (∀ i j, i<j → j≤k → f j<f i ∧ f j∣f i) := by
  induction k with
  | zero =>
    exact ⟨1,fun n x _ h hx => ⟨fun _ => x,rfl,
      fun _ _ => ⟨h.1.pos,Nat.dvd_refl _⟩,by intros;omega⟩⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := hg.offset_reset_child b c t u
    refine ⟨w,?_⟩
    intro n x hs h hx
    obtain ⟨d,hd,ht,h₁⟩ := hw n x hs h hx
    obtain ⟨f,_,hf,hh⟩ := hu n d hs h₁ ht
    refine ⟨fun i => match i with | 0 => x | j+1 => f j,rfl,?_,?_⟩
    · rintro (_|i) hi
      · exact ⟨h.1.pos,Nat.dvd_refl _⟩
      exact ⟨(hf i (by omega)).1,Nat.dvd_trans (hf i (by omega)).2 hd.dvd⟩
    rintro (_|i) (_|j) hi hj
    · omega
    · have hv := (hf j (by omega)).2
      exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_dvd h₁.1.pos hv)
        (hd.lt h.1.pos),Nat.dvd_trans hv hd.dvd⟩
    · omega
    exact hh i j (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_reset_child
#print axioms A211384Rounding.AboveTwo.offset_reset_floor
#print axioms A211384Rounding.AboveTwo.offset_reset_chain
#print axioms A211384Rounding.OffsetNoOdd.weaken
