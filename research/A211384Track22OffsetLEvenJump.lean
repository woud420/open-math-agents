import A211384Track22OffsetLEvenPair
import A211384Track22EvenFiveClash

/-!
# Every large even reset forces a large two-step rise at some prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.offset_even_descent (hg : AboveTwo) (b c t : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → w≤x →
      a (2*x)≤b*modulus (2*x) →
      ∃ d, Removed 2 x d ∧ t≤d ∧ 20≤d ∧ c*a (2*d-2)<a (2*d) := by
  let B := b+c+a (2*t)
  obtain ⟨u,hu⟩ := hg.offset_even_not_five B
  obtain ⟨v,hv⟩ := hg.offset_five_jump B
  refine ⟨u+v,?_⟩
  intro n x h hx hm
  have hc := h.low
  have hB : b≤B ∧ c≤B ∧ a (2*t)≤B := by unfold B;omega
  have h₀ : OffsetEven n B x := ⟨h.before,h.pos,h.below,by omega⟩
  have h₁ := Nat.le_trans hm (Nat.mul_le_mul_right _ hB.1)
  have hh : ∃ d, Removed 2 x d ∧ 20≤d ∧ B*a (2*d-2)<a (2*d) := by
    by_cases ht : 5∣x
    · exact hv n x h₀ (by omega) ht h₁
    exact hu n x h₀ (by omega) ht h₁
  obtain ⟨d,hd,hr,ha⟩ := hh
  have ht : t≤d := by
    apply Nat.le_of_not_lt
    intro he
    have := term_mono (by omega : 2*d≤2*t)
    have := Nat.le_mul_of_pos_right B (positive (by omega : 0<2*d-2))
    omega
  exact ⟨d,hd,ht,hr,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hB.2.1) ha⟩

theorem AboveTwo.offset_even_or_odd (hg : AboveTwo) (b c t : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → w≤x →
      a (2*x)≤b*modulus (2*x) →
      ∃ d, Removed 2 x d ∧ t≤d ∧
        (a (2*d)≤b*modulus (2*d) ∨ (Q 2 (2*d-1)≤b ∧ c*a (2*d-2)<a (2*d-1)
          ∧ a (2*d-1)=modulus (2*d-1))) := by
  obtain ⟨w,hw⟩ := hg.offset_even_descent b (2*(b+c+2)) t
  refine ⟨w,?_⟩
  intro n x h hx hm
  obtain ⟨d,hd,ht,h₀,ha⟩ := hw n x h hx hm
  obtain ⟨hd',hn⟩ := h.removed hd
  refine ⟨d,hd,ht,?_⟩
  by_cases hh' : a (2*d)≤b*modulus (2*d)
  · exact .inl hh'
  have h₁ := hd'.low
  have h₂ := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<2*d)) h₁
  have hh : ¬2*a (2*d-1)<a (2*d) := fun he => hh' (by
    rw [high_reset (by omega : 3≤2*d) he]
    exact Nat.le_mul_of_pos_left _ h₂)
  have hi := Nat.lt_of_mul_lt_mul_left (by rw [←Nat.mul_assoc];omega :
    2*((b+c+2)*a (2*d-2))<2*a (2*d-1))
  rw [Nat.add_mul,Nat.add_mul] at hi
  have hl := high_reset (by omega : 3≤2*d-1)
    (by rw [show 2*d-1-1=2*d-2 by omega];omega)
  right
  refine ⟨?_,by omega,hl⟩
  apply Nat.le_of_not_lt
  intro he
  have hs := step_small (by omega) hd'.low he
  exact hh' hs

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_even_descent
#print axioms A211384Rounding.AboveTwo.offset_even_or_odd
