import A211384Track22JointManyStart
import A211384Track22OffsetLEvenStop

/-!
# Even resets away from three descend to a reset in one odd residue class
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ManyNoOne (n b t : Nat) : Prop :=
  ∀ x, t≤x → 2*x<n → ¬2∣x → x%3=1 → Q 2 x≤b → b<Q 2 (x-1) → a x≤b*modulus x → False

def ManyEven (n b x : Nat) := OffsetEvenReset n b x ∧ ¬3∣x

theorem AboveTwo.many_odd_back (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → Prior n → w≤x → 2*x<n → ¬2∣x →
      x%3≠2 → Q 2 x≤b → Q 2 (x-1)≤b := by
  obtain ⟨u,hu⟩ := hg.odd_small b b
  refine ⟨u+t+3,?_⟩
  intro n x hs h hx hn ho hr hc
  apply Nat.le_of_not_lt
  intro hf
  have hm := step_small (by omega) hc hf
  by_cases he : 3∣x
  · exact Nat.not_lt_of_ge hm (hu _ _ h (by omega) hn ho (.inl he) hc)
  exact hs _ (by omega) hn ho (by omega) hc hf hm

theorem AboveTwo.many_child (hg : AboveTwo) (b t k : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → ManyEven n b x → w≤x →
      ∃ d, Removed 2 x d ∧ k≤d ∧ ManyEven n b d := by
  obtain ⟨u,hu⟩ := hg.odd_small b b
  obtain ⟨w,hw⟩ := hg.offset_even_or_odd b b (k+t+u+3)
  refine ⟨w,?_⟩
  intro n x hs h hx
  obtain ⟨d,hd,ht,ha⟩ := hw n x h.1.1 hx h.1.2
  obtain ⟨hh,hn⟩ := h.1.1.removed hd
  have ho : ¬3∣d := fun he => h.2 (Nat.dvd_trans he hd.dvd)
  refine ⟨d,hd,by omega,⟨hh,?_⟩,ho⟩
  rcases ha with hm|⟨hb,hj,hm⟩
  · exact hm
  have hv := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<2*d-1)) hb
  have he : a (2*d-1)≤b*modulus (2*d-1) := by rw [hm];exact Nat.le_mul_of_pos_left _ hv
  by_cases hi : 3∣2*d-1
  · exact False.elim (Nat.not_lt_of_ge he (hu _ _ hh.before (by omega)
      (by omega) (by omega) (.inl hi) hb))
  have hi : b<Q 2 (2*d-1-1) := by
    rw [show 2*d-1-1=2*d-2 by omega]
    apply Nat.lt_of_not_ge
    intro hc
    have h₁ := Nat.mul_le_mul_right (a (2*d-2)) hc
    rw [quot] at h₁
    have := term_mono (by omega : 2*d-1≤2*(2*d-2))
    omega
  exact False.elim (hs _ (by omega) (by omega) (by omega) (by omega) hb hi he)

theorem AboveTwo.many_floor (hg : AboveTwo) (b t k : Nat) :
    ∃ w, ∀ n x, ManyNoOne n b t → ManyEven n b x → k≤x →
      ∃ d, k≤d ∧ d≤w ∧ d∣x := by
  obtain ⟨w,hw⟩ := hg.many_child b t k
  refine ⟨w,?_⟩
  intro n x hs h hx
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x≤w
    · exact ⟨x,hx,hh,Nat.dvd_refl _⟩
    obtain ⟨d,hd,ht,h₁⟩ := hw n x hs h (by omega)
    obtain ⟨u,hu,hu',he⟩ := ih d (hd.lt h.1.1.pos) h₁ ht
    exact ⟨u,hu,hu',Nat.dvd_trans he hd.dvd⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.many_odd_back
#print axioms A211384Rounding.AboveTwo.many_child
#print axioms A211384Rounding.AboveTwo.many_floor
