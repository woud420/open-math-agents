import A211384Track22OffsetLEndTwo

/-!
# A fixed base with at most two distinct prime divisors needs no maximizing pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.end_nonmax (hg : AboveTwo) (k b : Nat) :
    ∃ w, ∀ q z, Prior (2*(q*z)) → IsPrime q → 1<z → z≤k → ¬ThreeDistinct z →
      w≤q → Q 2 (q*z)≤b → b*modulus (q*z)<a (q*z) := by
  obtain ⟨u,hu⟩ := hg.end_pair_bound (b*(b*a k)) k
  obtain ⟨v,hv⟩ := hg.triples.index (b*(b*a k))
  refine ⟨u+v+1,?_⟩
  intro q z h hq hz hk hd hw hc
  apply Nat.lt_of_not_ge
  intro hm
  rcases one_or_two hz with ⟨p,x,hp,hx,rfl,ho⟩|⟨p,s,x,hp,hs,hl,hx,rfl⟩
  · rw [Nat.mul_left_comm q p] at hc hm
    have := Nat.le_mul_of_pos_right q hx
    exact Nat.not_le_of_lt (hv (q*x) (by omega)) (end_one_cost hp hq hx ho hk hc hm)
  rw [Nat.mul_left_comm q p,Nat.mul_left_comm q s] at hc hm h
  have ht := end_pair_cost hp hs hq hl hx hd hk hc hm
  have hi := Nat.le_mul_of_pos_right s hx
  have hj := Nat.le_mul_of_pos_left (s*x) (by have := hp.large;omega : 0<p)
  have := hu p s (q*x) h hp hs hl (by omega) ht
  have := Nat.le_mul_of_pos_right q hx
  omega

theorem AboveTwo.end_previous (hg : AboveTwo) (k b : Nat) :
    ∃ w, ∀ q z, Prior (2*(q*z)) → IsPrime q → 1<z → z≤k → ¬ThreeDistinct z →
      w≤q → Q 2 (q*z)≤b → Q 2 (q*z-1)≤Q 2 (q*z) := by
  obtain ⟨u,hu⟩ := hg.end_nonmax k b
  refine ⟨u+3,?_⟩
  intro q z h hq hz hk hd hw hc
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  apply Nat.le_of_not_lt
  intro he
  exact Nat.not_le_of_lt (hu q z h hq hz hk hd (by omega) hc)
    (Nat.le_trans (step_small (by omega : 3≤q*z) (Nat.le_refl _) he)
      (Nat.mul_le_mul_right _ hc))

theorem AboveTwo.end_low_odd (hg : AboveTwo) (hc : 2≤c) (k b t : Nat) :
    ∃ w, ∀ q z, Prior (2*(q*z)) → IsPrime q → 1<z → z≤k → ¬ThreeDistinct z →
      w≤q → Q 2 (q*z)≤b → ∃ y, OffsetOddWitness (2*(q*z)) (c^6*b) c t y := by
  obtain ⟨u,hu⟩ := hg.end_previous k b
  obtain ⟨v,hv⟩ := hg.offset_rich_odd hc b t
  refine ⟨u+v+1,?_⟩
  intro q z h hq hz hk hd hw hl
  have h₁ := Nat.le_trans (hu q z h hq hz hk hd (by omega) hl) hl
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  obtain ⟨y,_,hy⟩ := hv _ _ h (by omega) (by omega) h₁
  exact ⟨y,hy⟩

theorem AboveTwo.end_first (hg : AboveTwo) (hc : 2≤c) (k t : Nat) :
    ∃ w, ∀ p q z, Prior (p*q*z) → Pair p q → p≤q → 1<z → z≤k → ¬ThreeDistinct z →
      w≤q → Q p (q*z)≤Q p z →
      p=2 ∧ Q 2 (q*z-1)≤Q 2 (q*z) ∧
        ∃ y, OffsetOddWitness (p*q*z) (c^6*a (2*k)) c t y := by
  obtain ⟨u,hu⟩ := hg.triples.odd_finite k
  obtain ⟨v,hv⟩ := hg.end_previous k (a (2*k))
  obtain ⟨s,hs⟩ := hg.end_low_odd hc k (a (2*k)) t
  refine ⟨u+v+s+2,?_⟩
  intro p q z h hp hl hz hk hd hw hh
  have hi := hp.left.large
  have hj := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have ht := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  have h₂ : p=2 := by
    by_cases he : p=2
    · exact he
    have := hu p q z h (by omega) hl hz hk hh
    omega
  subst p
  rw [Nat.mul_assoc] at h ⊢
  have hb := Nat.le_trans hh (bounded_transfer (by omega : 0<z) hk)
  exact ⟨rfl,hv q z h hp.right hz hk hd (by omega) hb,
    hs q z h hp.right hz hk hd (by omega) hb⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.end_nonmax
#print axioms A211384Rounding.AboveTwo.end_previous
#print axioms A211384Rounding.AboveTwo.end_low_odd
#print axioms A211384Rounding.AboveTwo.end_first
