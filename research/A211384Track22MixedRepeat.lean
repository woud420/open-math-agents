import A211384Track22MixedShape
import A211384Track22OffsetLEvenStop
import A211384Track22SixtyFour

/-!
# A forced large reset at twice the successor of a repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.repeat_centers (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x p, OddBand n b x → IsPrime p → p^2∣x → w≤p →
      p%192=127 ∧ 12*(p+1)<n ∧ Q 2 p≤b ∧ Q 2 (2*(p+1))≤b ∧ Q 2 (6*(p+1))≤b := by
  obtain ⟨u,hu⟩ := hg.triples.square_sixtyfour b
  obtain ⟨v,hv⟩ := hg.triples b
  refine ⟨u+v+20,?_⟩
  intro n x p h hp hd hw
  have hi := square_lower (by omega : 20≤p)
  have hn := h.low.2.1
  have hr := hu _ _ _ h.before (by omega) hp h.odd hd hn h.low.2.2
  have h₁ := h.part (Nat.dvd_trans (by rw [Nat.pow_two];exact Nat.dvd_mul_right .. : p∣p^2) hd) hp.large
  obtain ⟨_,hl,h₂⟩ := h.part hd (by omega)
  have hb : Q 2 (p^2-1)≤b := by
    rw [Nat.pow_succ'] at h₂ ⊢
    exact back_power hp (by omega) h₂ (hv _ (by rw [Nat.pow_one];omega))
  have he := h.before.six_neighbor hp (by omega) hl hb (by omega)
  have hh := h.before.scale twoPrime (by omega : 1<2*(p+1)) (by decide : 0<3)
    (.inr (by decide)) (by omega)
  rw [show 3*(2*(p+1))=6*(p+1) by omega] at hh
  exact ⟨hr,by omega,h₁.2.2,Nat.le_trans hh he,he⟩

theorem AboveTwo.repeat_jump (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x p, OddBand n b x → IsPrime p → p^2∣x → w≤p →
      p%192=127 ∧ OffsetEven n b (p+1) ∧ OffsetEven n b (3*(p+1)) ∧
        c*b<Q 2 (2*p+1) ∧ c*a (2*p+1)<a (2*(p+1)) ∧ a (2*(p+1))=modulus (2*(p+1)) := by
  obtain ⟨u,hu⟩ := hg.repeat_centers b
  let B := (c+2)*b+b
  obtain ⟨v,hv⟩ := hg.triples.isolated B
  refine ⟨u+2*v+50,?_⟩
  intro n x p h hp hd hw
  obtain ⟨hr,hn,h₁,h₂,h₃⟩ := hu _ _ _ h hp hd (by omega)
  have hh : B<Q 2 (2*p+1) := by
    apply Nat.lt_of_not_ge
    intro he
    have ha := h.before.odd_divisor (by omega : 1<(2*p+1)/3) (by omega : ¬2∣2*p+1)
      ⟨3,by omega⟩ (by omega)
    exact hv n _ _ h.before (by omega) (by omega) (by omega) (by omega)
      (Nat.le_trans ha he) (show Q 2 p≤B by unfold B;omega)
  have ha : (c+2)*a (2*p+1)<a (2*(p+1)) := by
    apply Nat.lt_of_not_ge
    intro he
    have := offset_back_large (by omega : 3≤2*(p+1)) h₂
      (by rw [show 2*(p+1)-1=2*p+1 by omega];exact he)
    rw [show 2*(p+1)-1=2*p+1 by omega] at this
    unfold B at hh
    omega
  unfold B at hh
  rw [Nat.add_mul] at hh ha
  exact ⟨hr,⟨h.before,by omega,by omega,h₂⟩,⟨h.before,by omega,by omega,
    by rw [show 2*(3*(p+1))=6*(p+1) by omega];exact h₃⟩,
    by omega,by omega,high_reset (by omega) (by rw [show 2*(p+1)-1=2*p+1 by omega];omega)⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.repeat_centers
#print axioms A211384Rounding.AboveTwo.repeat_jump
