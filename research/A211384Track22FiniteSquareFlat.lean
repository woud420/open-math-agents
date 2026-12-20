import A211384Track22FiniteSquareExplicit

/-!
# Propagating a doubling bound from a short interval

Let b=pj, e=b+j. If Q₂≤k throughout [b,e], each odd u≤j supplies
d=⌈b/u⌉ with Q₂(d)≤k by Prior. The two choices u and u−2 suffice
to bound a(y)/a(x) for 2p≤x≤y≤2x and y≤e/2. Smaller x can be moved
into this range by an odd multiple.
-/
namespace A211384Rounding

variable {p j b e x y k n m d u : Nat}

structure SquareFlat (p j k : Nat) : Prop where
  size : 24≤j
  large : 3≤k
  before : Prior (2*(p*j+j)+1)
  bound : ∀ i, p*j ≤ i → i ≤ p*j+j → Q 2 i≤k

private theorem SquareFlat.edge (h : SquareFlat p j k) (hp : 3≤p)
    (hu : 0<u) (ho : ¬2∣u) (hj : u≤j) :
    ∃ d, p*j≤u*d ∧ u*d<p*j+u ∧ a (2*d)≤k*a d := by
  have h₀ := h.size
  have h₁ := lt_index (by omega : 1<p) (by omega : 0<j)
  obtain ⟨d,hd,h₂,h₃⟩ := ceil_mul hu (by omega : 0<p*j)
  rw [Nat.mul_comm d] at h₂ h₃
  have h₄ : 1<d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=u)
    rw [Nat.mul_one];omega
  have h₅ := h.before.row (by decide : 0<2) hu h₄ (.inr ho) (by omega)
  have h₆ := Nat.mul_le_mul_right (a d) (Nat.le_trans h₅ (h.bound _ h₂ (by omega)))
  rw [quot] at h₆
  exact ⟨d,h₂,h₃,h₆⟩

private theorem SquareFlat.local_bound (h : SquareFlat p j k) (hp : 3≤p)
    (hx : 2*p≤x) (hy : y≤2*x) (he : 2*y≤p*j+j) : a y≤k^2*a x := by
  have hs := h.size
  have h₀ := Nat.mul_le_mul_right j hp
  have hk := h.large
  by_cases ha : y≤x
  · exact Nat.le_trans (term_mono ha)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<k)))
  obtain ⟨u,hu,ho,h₁,h₂⟩ := odd_above (by omega : 0<x) (by omega : 0<p*j)
  have hj : u≤j := by
    have h₃ := Nat.mul_le_mul_left (j-2) hx
    rw [Nat.mul_left_comm,Nat.mul_sub_right_distrib,Nat.mul_comm j p,Nat.mul_comm 2 p] at h₃
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<x)
    rw [Nat.sub_mul] at h₃
    have := Nat.mul_le_mul_left p hs
    rw [Nat.mul_comm p 24] at this
    omega
  obtain ⟨d,hd,h₃,h₄⟩ := h.edge hp hu ho hj
  have h₅ : d≤x := by
    by_contra! ht
    have := Nat.mul_le_mul_left u (show x+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have h₆ := Nat.le_trans h₄ (Nat.mul_le_mul_left k (term_mono h₅))
  have ht : 3≤u := by
    by_contra! hv
    rw [show u=1 by omega,Nat.one_mul] at h₁
    omega
  rw [Nat.pow_two,Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul_left k h₆)
  by_cases hz : u=3
  · subst u
    exact Nat.le_trans (term_mono (by omega : y≤2*d))
      (Nat.le_mul_of_pos_left _ (by omega : 0<k))
  obtain ⟨d',hd',h₇,h₈⟩ := h.edge hp (by omega : 0<u-2) (by omega) (by omega)
  have h₉ : x≤d' := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<u-2)
    rw [Nat.sub_mul]
    omega
  have h₁₀ : d'≤2*d := by
    by_contra! hv
    have h₁₁ := Nat.mul_le_mul_left (u-2) (by omega : 2*d+1≤d')
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at h₁₁
    have := Nat.mul_le_mul_right d (by omega : u≤(u-2)*2)
    omega
  exact Nat.le_trans (term_mono (by omega : y≤2*d'))
    (Nat.le_trans h₈ (Nat.mul_le_mul_left k (term_mono h₁₀)))

theorem SquareFlat.two (h : SquareFlat p j k) (hp : 3≤p) (hx : 0<x)
    (hy : y≤2*x) (he : 2*y≤p*j+j) : a y≤k^2*a x := by
  have hk := h.large
  by_cases hs : 2*p≤x
  · exact h.local_bound (by omega) hs hy he
  by_cases ht : x=1
  · subst x
    have h₀ := Nat.le_self_pow (by decide : 2≠0) k
    apply Nat.le_trans (term_mono hy)
    rw [Nat.mul_one,show a 2=3 by decide,show a 1=1 by decide,Nat.mul_one]
    omega
  obtain ⟨m,hm,ho,h₁,h₂⟩ := odd_above hx (by omega : 0<2*p)
  have h₃ := Nat.mul_le_mul_left p h.size
  rw [Nat.mul_comm p 24] at h₃
  have h₄ := h.local_bound (by omega) h₁ (Nat.le_refl (2*(m*x))) (by omega)
  have h₅ := h.before.row (by decide : 0<2) hm (by omega : 1<x) (.inr ho) (by omega)
  have h₆ : Q 2 (m*x)≤k^2 := Nat.le_of_mul_le_mul_right (by rw [quot];exact h₄)
    (positive (Nat.mul_pos hm hx))
  have h₇ := Nat.mul_le_mul_right (a x) (Nat.le_trans h₅ h₆)
  rw [quot] at h₇
  exact Nat.le_trans (term_mono hy) h₇

theorem SquareFlat.iterate (h : SquareFlat p j k) (hp : 3≤p) (hx : 0<x)
    (hy : y≤2^m*x) (he : 2*y≤p*j+j) : a y≤k^(2*m)*a x := by
  induction m generalizing y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hy
    rw [Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact term_mono hy
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hy
    let z := max 1 ((y+1)/2)
    have hz : z≤2^m*x := by
      have := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=m)) hx
      unfold z;omega
    have h₁ := h.two hp (by unfold z;omega : 0<z) (by unfold z;omega : y≤2*z) he
    have h₂ := Nat.mul_le_mul_right j hp
    have h₃ := h.size
    have h₄ := ih hz (by unfold z;omega)
    rw [Nat.mul_succ,Nat.add_comm,Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans h₁ (Nat.mul_le_mul_left (k^2) h₄)

theorem SquareFlat.quotient (h : SquareFlat p j k) (hp : 3≤p) (hx : 0<x)
    (hu : 1<u) (he : 2*(u*x)≤p*j+j) : Q u x≤k^(4*Nat.log 2 u) := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) u
  have h₂ : 0<Nat.log 2 u := by
    by_contra! hn
    rw [show Nat.log 2 u=0 by omega] at h₁
    norm_num at h₁
    omega
  have h₃ := h.iterate hp hx (Nat.mul_le_mul_right x h₁.le) he
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot]
  exact Nat.le_trans h₃ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by have := h.large;omega : 0<k) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.SquareFlat.two
#print axioms A211384Rounding.SquareFlat.iterate
#print axioms A211384Rounding.SquareFlat.quotient
