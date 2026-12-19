import A211384Track22ThreeLarge

/-!
# A low quotient that is minimal above a controlled threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


/-- Obtain a minimum c with a witness beyond any prescribed function of
its threshold u. The upper bound on u is uniform in n. -/
theorem low_floor (b t : Nat) (f : Nat → Nat) :
    ∃ w, ∀ n x, w≤x → 2*x<n → Q 2 x≤b →
      ∃ u c y, t≤u ∧ u≤w ∧ c≤b ∧ Lower n 2 u c ∧ f u≤y ∧ 2*y<n ∧ Q 2 y=c := by
  induction b with
  | zero =>
    refine ⟨1,?_⟩
    intro n x hx _ hc
    have := q_pos (by decide : 0<2) (by omega : 0<x)
    omega
  | succ b ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨t+w+f (t+w),?_⟩
    intro n x hx hl hc
    by_cases he : ∃ y, t+w≤y ∧ 2*y<n ∧ Q 2 y≤b
    · obtain ⟨y,hy,hi,hd⟩ := he
      obtain ⟨u,c,z,hu,hu',hv,hb,hz,hn,hm⟩ := hw n y (by omega) hi hd
      exact ⟨u,c,z,hu,by omega,by omega,hb,hz,hn,hm⟩
    have h : Lower n 2 (t+w) (b+1) := fun y hy hi =>
      Nat.le_of_not_lt fun hd => he ⟨y,hy,hi,by omega⟩
    exact ⟨t+w,b+1,x,by omega,by omega,by omega,h,by omega,hl,
      Nat.le_antisymm hc (h x (by omega) hl)⟩

structure FlatStart (n c y : Nat) : Prop where
  before : Prior n
  large : 3≤y
  early : 2*y<n
  low : Q 2 y=c
  prev : c<Q 2 (y-1)
  cost : a y≤c*modulus y

theorem FlatStart.same (h : FlatStart n c y) (hf : Lower n 2 t c)
    (hd : y=r*u) (ho : ¬2∣r) (ht : t≤u) (hu : 1<u) : Q 2 u=c := by
  have hn := h.early
  have hy := h.large
  subst y
  have hr : 0<r := by omega
  exact Nat.le_antisymm (Nat.le_trans (h.before.scale twoPrime hu hr (.inr ho) hn)
    (Nat.le_of_eq h.low)) (hf u ht (by have := Nat.le_mul_of_pos_left u hr;omega))

theorem FlatStart.many (h : FlatStart n c y) (hf : Lower n 2 t c)
    (ht : 1<t) (hh : ThreeLarge y t) :
    ∃ p q u v, IsPrime p ∧ IsPrime q ∧ p≠2 ∧ q≠2 ∧ p≠q ∧
      y=p*u ∧ y=q*v ∧ t≤u ∧ t≤v ∧ Q 2 u=c ∧ Q 2 v=c := by
  obtain ⟨p,q,⟨hp,u,hu,h₁⟩,⟨hq,v,hv,h₂⟩,ho,ho',hne⟩ := hh.odd_pair
  exact ⟨p,q,u,v,hp,hq,ho,ho',hne,hu,hv,h₁,h₂,
    h.same hf hu (odd_prime_not_even hp (by have := hp.large;omega)) h₁ (by omega),
    h.same hf hv (odd_prime_not_even hq (by have := hq.large;omega)) h₂ (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.low_floor
#print axioms A211384Rounding.FlatStart.same
#print axioms A211384Rounding.FlatStart.many
