import A211384Track22FiniteSquareWidth

/-!
# An explicit lower bound for the width at equal endpoints

Suppose p² is a unit with A=X^m and W=A−a(p(p−1))=X(1+rY).
If W fits below a(pj), equal endpoint quotients force
X ≤ (2(r+1))^(16(⌊log₂p⌋+1)), unless r=1 and m is even.
-/
namespace A211384Rounding

variable {p j k n m x y z b e u r : Nat}

theorem square_width_flat (hp : 193≤p) (ht : Nat.Prime p) (he : p=2*j+1)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hs : a (p*(p-1))+a p*(1+r*a (p-1))=a (p*p))
    (hw : a p*(1+r*a (p-1))≤a (p*j)) (hu : Q 2 (p*j)=Q 2 (p*j+j)) :
    SquareFlat p j (Q 2 (p*j)) ∧ Q 2 (p*j)∣a (p-1)*(1+r*a p) ∧
      Q 2 (p*j)*a (p-1)∣a (p*p-1) := by
  let u := Q 2 (p*j)
  let b := p*j
  let e := p*j+j
  have hb : 2*b=p*(p-1) := by unfold b;rw [Nat.mul_left_comm,show p-1=2*j by omega]
  have h₀ : p*p=2*e+1 := by
    conv => lhs;arg 2;rw [he]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p 2]
    unfold e
    omega
  have h₁ : p*p-1=2*e := by omega
  have h₂ := Nat.le_mul_of_pos_right p (by omega : 0<j)
  have h₃ : p-1∣e := ⟨j+1,by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul]
    unfold e
    omega⟩
  have h₆ := prime_step (prime_iff.mpr ht) (by omega)
  have h₇ : u*a b=a (p*(p-1)) := by unfold u;rw [quot,hb]
  have h₈ : u*a e=a (p*p-1) := by unfold u; rw [hu,quot,h₁]
  have h₉ : u*(a e-a b)=a (p-1)*(1+r*a p) := by
    rw [Nat.mul_add,Nat.mul_one,show a (p-1)*(r*a p)=a p*(r*a (p-1)) by ac_rfl,Nat.mul_sub,h₇,h₈]
    rw [Nat.mul_add,Nat.mul_one] at hs
    omega
  have h₁₂ : Q 2 j≤u := h.row (by decide : 0<2) (by omega : 0<p)
    (by omega) (.inr (by omega)) (by unfold e at h₀;omega)
  have h₁₃ := h.pack_thirtySeven (by omega : 96≤j) (by unfold e at h₀;omega)
  refine ⟨⟨by omega,by change 3≤u;omega,?_,?_⟩,⟨_,h₉.symm⟩,?_⟩
  · rw [h₀] at h
    exact h
  · intro i hi hj
    have h₁₆ := Nat.mul_le_mul_left u (term_mono (show b≤ i from hi))
    have h₁₇ := term_mono (Nat.mul_le_mul_left 2 (show i ≤ e from hj))
    have h₁₈ := term_mono (show b ≤ i from hi)
    rw [←quot 2 i,←h₁,←h₈] at h₁₇
    change Q 2 i≤u
    change a p*(1+r*a (p-1))≤a b at hw
    apply Nat.le_of_not_lt
    intro hd
    have h₁₉ := Nat.mul_le_mul_right (a i) (show u+1≤Q 2 i by omega)
    rw [Nat.succ_mul] at h₁₉
    omega
  · rw [←h₈]
    exact Nat.mul_dvd_mul_left _ (divides h₃)

theorem prior_square_width_bound (hp : 193≤p) (ht : Nat.Prime p) (he : p=2*j+1)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hs : a (p*(p-1))+a p*(1+r*a (p-1))=a (p*p))
    (hw : a p*(1+r*a (p-1))≤a (p*j)) (hu : Q 2 (p*j)=Q 2 (p*j+j))
    (ha : a (p*p)=a p^m) (hr : r≠1 ∨ ¬Even m) :
    a p≤(2*(r+1))^(16*(Nat.log 2 p+1)) := by
  obtain ⟨hf,hk,hd⟩ := square_width_flat hp ht he h hh hs hw hu
  have h₁ := lt_index (by omega : 1<p) (by omega : 0<p)
  have hm : 0<m := by
    by_contra! hv
    rw [show m=0 by omega,Nat.pow_zero] at ha
    have := above (by omega : 1<p*p)
    omega
  have h₂ := square_width_cost (positive (by omega : 0<p-1))
    (prime_step (prime_iff.mpr ht) (by omega)) hk hd (ha.symm.trans hh) hm hr
  apply Nat.le_of_not_lt
  intro hc
  have h₃ := Nat.pow_lt_pow_left hc (by omega : m≠0)
  have h₄ := Nat.pow_le_pow_left h₂ (16*(Nat.log 2 p+1))
  rw [←Nat.pow_mul,Nat.mul_comm _ m,Nat.pow_mul] at h₃
  exact Nat.not_lt_of_ge (Nat.le_trans (hf.top (by omega) he hh) h₄) (by rwa [ha])

end A211384Rounding
#print axioms A211384Rounding.square_width_flat
#print axioms A211384Rounding.prior_square_width_bound
