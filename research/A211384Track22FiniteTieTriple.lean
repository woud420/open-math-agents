import A211384Track22FiniteLaneBinary

/-!
# A smaller doubling violation on the two exceptional triple supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_triple (h : Prior n) (ht : ThreeDistinct z) (hf : ¬SmallFour z)
    (hz : 1<z) (hn : z<n) (ha : 2*a (z-1)<a z) (hm : a (2*z)=modulus (2*z))
    (hu : a (z-1)<2*Q 2 z) :
    (∃ x, 1<x ∧ z=30*x ∧ ThreePrimesOnly 2 3 5 x ∧ a (10*x)<2*Q 2 (6*x)) ∨
    (∃ x, 1<x ∧ z=105*x ∧ ThreePrimesOnly 3 5 7 x ∧ a (14*x)<Q 2 (10*x)) := by
  obtain ⟨r,s,t,x,hr,hs,ht',hi,hj,hx,hc,rfl⟩ := three_without_four (by omega) ht hf
  have hx' : 1<x := by
    apply Nat.lt_of_le_of_ne hx
    intro he
    subst x
    rw [Nat.mul_one] at hn ha hm hu
    have := h.end_binary_squarefree hr hs ht' hi hj hn ha hm
    omega
  have hl := hr.large
  by_cases he : r=2 ∧ s=3 ∧ t=5
  · obtain ⟨rfl,rfl,rfl⟩ := he
    left
    rw [show 2*(3*(5*x))=30*x by omega] at hm hu
    have hh := small_thirty_rise hx hc hm hu
    rw [show 12*x=2*(6*x) by omega,←quot 2 (6*x),Nat.mul_comm (a (6*x)),←Nat.mul_assoc] at hh
    exact ⟨x,hx',by omega,hc,Nat.lt_of_mul_lt_mul_right hh⟩
  by_cases he' : r=3 ∧ s=5 ∧ t=7
  · obtain ⟨rfl,rfl,rfl⟩ := he'
    right
    rw [show 3*(5*(7*x))=105*x by omega] at hm hu ha hn
    have hh := h.small_105_rise hx hn hc ha hm hu
    have hv := Nat.lt_of_lt_of_le hh (term_mono (by omega : 15*x≤2*(10*x)))
    rw [←quot 2 (10*x),Nat.mul_comm (a (10*x))] at hv
    exact ⟨x,hx',by omega,hc,Nat.lt_of_mul_lt_mul_right hv⟩
  have hx'' := Nat.mul_le_mul hr.large (Nat.mul_le_mul hs.large (Nat.mul_le_mul ht'.large hx))
  have hh := h.grid_three_bound hr hs ht' hx hc (reset_large (by omega) ha) hm hn
    (grid_three hr hs ht' hi hj (by omega) (by omega))
  have hw := Nat.mul_le_mul (by omega : 3≤s) (by omega : 2≤2*x)
  have hd := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (by decide : 2≤a (3*2)) (term_mono hw))) hh
  rw [Nat.mul_comm _ 2] at hd
  omega

theorem Prior.tie_triple_drop (h : Prior n) (ht : ThreeDistinct z) (hf : ¬SmallFour z)
    (hz : 1<z) (hn : z<n) (ha : 2*a (z-1)<a z) (hm : a (2*z)=modulus (2*z))
    (hu : a (z-1)<2*Q 2 z) :
    ∃ i, 10 < i ∧ 5*i≤z ∧ 2∣i ∧ (3∣i ∨ 5∣i) ∧ z≤11*i ∧ a (7*i/5)<2*Q 2 i := by
  rcases h.tie_triple ht hf hz hn ha hm hu with ⟨x,hx,hr,_,hh⟩|⟨x,hx,hr,_,hh⟩
  · exact ⟨6*x,by omega,by omega,by omega,by omega,by omega,
      Nat.lt_of_le_of_lt (term_mono (by omega)) hh⟩
  exact ⟨10*x,by omega,by omega,by omega,by omega,by omega,
    Nat.lt_of_le_of_lt (term_mono (by omega)) (by omega : a (14*x)<2*Q 2 (10*x))⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_triple
#print axioms A211384Rounding.Prior.tie_triple_drop
