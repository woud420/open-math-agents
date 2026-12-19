import A211384Track22Visible

/-!
# The least nonincrease after the equality at product twelve
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def StrictBefore (n : Nat) := ∀ p q z, Pair p q → 1<z → 12<p*q*z → p*q*z<n →
  Q p z<Q p (q*z)

structure FirstWeak (p q z : Nat) : Prop where
  pair : Pair p q
  base : 1<z
  large : 12<p*q*z
  before : StrictBefore (p*q*z)
  weak : Q p (q*z)≤Q p z

theorem tiny (h : Pair p q) (hz : 1<z) (hl : p*q*z≤12) :
    z=2 ∧ (p=2 ∧ q=3 ∨ p=3 ∧ q=2) := by
  have hp := h.left.large
  have hq := h.right.large
  have hv := h.odd
  have ht : 6≤p*q := by
    rcases hv with h₁|h₂
    · exact Nat.mul_le_mul (by omega : 3≤p) (by omega : 2≤q)
    exact Nat.mul_le_mul (by omega : 2≤p) (by omega : 3≤q)
  have h₁ := Nat.mul_le_mul_right z ht
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left p hq) hz
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul_right q hp) hz
  have hs := Nat.mul_le_mul_left (p*q) hz
  by_cases h₄ : p=2
  · subst p
    omega
  have : p=3 := by omega
  subst p
  omega

theorem StrictBefore.prior (h : StrictBefore n) : Prior n := by
  intro p q z hp hz hl
  by_cases hm : 12<p*q*z
  · exact Nat.le_of_lt (h p q z hp hz hm hl)
  obtain ⟨rfl,hh⟩ := tiny hp hz (by omega)
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem weak_of_drop (h : ¬Prior n) :
    ∃ p q z, FirstWeak p q z ∧ p*q*z<n := by
  let P := fun i => ∃ p q z, Pair p q ∧ 1<z ∧ p*q*z=i ∧ 12<i ∧ i<n ∧ Q p (q*z)≤Q p z
  have he : ∃ i, P i := by
    apply Classical.byContradiction
    intro hn
    apply h
    apply StrictBefore.prior
    exact fun p q z hp hz hm hl => Nat.lt_of_not_ge fun hd =>
      hn ⟨_,p,q,z,hp,hz,rfl,hm,hl,hd⟩
  obtain ⟨i,⟨p,q,z,hp,hz,hi,hm,hl,hd⟩,hb⟩ := least_of_exists he
  subst i
  refine ⟨p,q,z,⟨hp,hz,hm,?_,hd⟩,hl⟩
  intro u v t hh ht hg hw
  exact Nat.lt_of_not_ge fun hd' =>
    hb (u*v*t) hw ⟨u,v,t,hh,ht,rfl,hg,Nat.lt_trans hw hl,hd'⟩

end A211384Rounding
#print axioms A211384Rounding.tiny
#print axioms A211384Rounding.StrictBefore.prior
#print axioms A211384Rounding.weak_of_drop
