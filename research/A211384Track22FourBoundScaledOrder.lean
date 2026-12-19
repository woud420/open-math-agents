import A211384Track22FourBoundScaledGrid

/-!
# Spacing for arbitrary scaled pair centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure FbOrdered (n b p q r s x : Nat) (t : Nat) extends FbScaled n b p q r s x where
  lim : t≤q*(r*x)
  left : 2*(q*(r*x))+3≤q*(s*x)
  right : 2*(q*(s*x))+10≤r*(s*x)
  final : 2*p<q
  qx : q≤q*(r*x)

theorem AboveTwo.fb_ordered (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n p q r s x, FbScaled n b p q r s x → w≤r → FbOrdered n b p q r s x t := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  refine ⟨t+u+1000,?_⟩
  intro n p q r s x f hw
  have h := f.before
  have hh := f.hp₀
  have hi := f.hi
  have hj := f.hj
  have hk := f.hk
  have hx := f.hx
  have hn := f.grid.below
  have h₁ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₂ := Nat.mul_le_mul_left q (by omega : r+1≤s)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  have h₃ := Nat.mul_le_mul_right s (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₄ := Nat.mul_le_mul_right (r*s) (by omega : p+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₄
  have h₅ := Nat.le_mul_of_pos_left (q*(r*s)) (by omega : 0<p)
  have h₆ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  have h₇ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<p)
  have h₈ : 2*(p*(r*s))<q*(r*s) := Nat.lt_of_not_ge fun he =>
    hu n _ _ h (by omega) (by omega) he (by omega) f.grid.eight f.grid.ten
  have h₉ : 2*(q*r)<q*s := Nat.lt_of_not_ge fun he =>
    hu n _ _ h (by omega) (by omega) he (by omega) f.grid.five f.grid.six
  have h₁₀ : 2*(q*s)<r*s := Nat.lt_of_not_ge fun he =>
    hu n _ _ h (by omega) (by omega) he (by omega) f.grid.six f.grid.seven
  rw [Nat.mul_left_comm 2 q] at h₉
  rw [←Nat.mul_assoc] at h₈ h₁₀
  have h₁₁ := Nat.mul_le_mul_left q (Nat.lt_of_mul_lt_mul_left h₉ : 2*r+1≤s)
  have h₁₂ := Nat.mul_le_mul_right s (Nat.lt_of_mul_lt_mul_right h₁₀ : 2*q+1≤r)
  rw [Nat.mul_succ,Nat.mul_left_comm q 2] at h₁₁
  rw [Nat.succ_mul,Nat.mul_assoc] at h₁₂
  have h₁₃ := Nat.mul_le_mul_right x h₁₁
  have h₁₄ := Nat.mul_le_mul_right x h₁₂
  simp only [Nat.add_mul,Nat.mul_assoc] at h₁₃ h₁₄
  have h₁₅ := Nat.le_mul_of_pos_right q hx
  have h₁₆ := Nat.le_mul_of_pos_right s hx
  have h₁₇ := Nat.le_mul_of_pos_right (q*r) hx
  rw [Nat.mul_assoc] at h₁₇
  exact ⟨f,by omega,by omega,by omega,Nat.lt_of_mul_lt_mul_right h₈,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_ordered
