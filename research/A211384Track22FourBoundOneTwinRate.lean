import A211384Track22FourBoundOneFlexPack

/-!
# The cost at the first and subsequent deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure TwinRate (p k : Nat) : Prop where
  start : 1≤k
  floor : 2^(2*(k+1))<p ∨ 1251*1001^(2*k+1)≤500^(2*k+1)*(500*(2*p))
  cap : p≤6*5^k

theorem TwinRate.cube (g : TwinRate p k) : p≤4*3^(2*k) := by
  apply Nat.le_trans g.cap
  have hi := g.start
  clear g
  induction hi with
  | refl => decide
  | step hl ih =>
    rename_i i
    change 6*5^(i+1)≤4*3^(2*(i+1))
    rw [Nat.pow_succ',Nat.mul_add,Nat.pow_add]
    omega

theorem SingleTwin.head (f : SingleTwin n b p A t) (g : TwinRate p k)
    (hd : Removed p A d) (ht : t≤d) :
    halfQ (p*d)*Q p d≤b^(2*(k+1))*halfQ (p*d)^(2*(k+1)) := by
  have h₀ := f.lo
  have h₁ := f.large
  obtain ⟨h₂,h₃,hn⟩ := f.part_pair hd.dvd (by omega)
  have h₄ := Nat.mul_le_mul_right d h₀
  have h₅ := f.before.single_cube (by omega : 10000≤d) (by omega) hn h₂ h₃
    (Nat.mul_le_mul_right _ g.cube)
  rw [←quot p] at h₅
  have h₆ : Q p d ≤ b^(2*k+2)*halfQ (p*d)^(2*k+1) :=
    Nat.le_of_mul_le_mul_right h₅ (positive (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₆)
  rw [Nat.mul_left_comm,←Nat.pow_succ',show 2*k+1+1=2*(k+1) by omega]
  exact Nat.le_refl _

theorem SingleTwin.price (f : SingleTwin n b p A t) (g : TwinRate p k)
    (hd : Removed p A d) (ht : t≤d) (he : (p*d)%3=1) :
    halfQ (p*d)^(k+1)*Q p d≤b^(2*(k+1))*halfQ (p*d)^(2*(k+1)) := by
  have h₀ := f.lo
  have h₁ := f.large
  obtain ⟨h₂,h₃,hn⟩ := f.part_pair hd.dvd (by omega)
  have h₄ := Nat.mul_le_mul_right d h₀
  have h₅ := f.trial.third (Nat.mul_dvd_mul_left p hd.dvd) (by omega)
    (Nat.mul_lt_mul_of_pos_left (hd.lt f.pos) (by omega)) he
  have hv := f.before.twin_upper (by omega) h₀ g.cap hn h₂ h₃ h₅
  apply Nat.le_trans (Nat.mul_le_mul_left _ hv)
  rw [Nat.mul_left_comm,←Nat.pow_add,show k+1+(k+1)=2*(k+1) by omega]
  exact Nat.le_refl _

theorem SingleTwin.flex_last (f : SingleTwin n b p A t) (g : TwinRate p k)
    (hd : Removed p A d) (ht : t≤d) (hc : (p*d)%3=1) :
    halfQ (p*d)^(2*(k+1))≤b^(2*(k+1)+1)*Q p A := by
  rcases g.floor with he|he
  · exact f.last hd ht he
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := f.top hd (by omega)
  have h₃ := Nat.mul_le_mul_right d h₀
  have h₄ := f.trial.third (Nat.mul_dvd_mul_left p hd.dvd) (by omega)
    (Nat.mul_lt_mul_of_pos_left (hd.lt f.pos) (by omega)) hc
  have h₅ := Nat.mul_le_mul_right A he
  rw [Nat.mul_assoc (500^_),Nat.mul_assoc 500,Nat.mul_assoc 2] at h₅
  have h₆ := f.before.flex_pack (by omega : 10000≤(p*d-1)/3) (by omega : p*d=3*((p*d-1)/3)+1)
    h₄ (by omega) h₅ f.low.2.1
  have h₇ := Nat.mul_le_mul_right (a (p*A)) f.low.2.2
  rw [quot] at h₇
  apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
  rw [Nat.pow_succ b (2*(k+1)),Nat.mul_assoc _ _ (a A),quot,Nat.mul_assoc,
    show 2*(k+1)=2*k+1+1 by omega]
  exact Nat.le_trans h₆ (Nat.mul_le_mul_left _ h₇)

end A211384Rounding
#print axioms A211384Rounding.TwinRate.cube
#print axioms A211384Rounding.SingleTwin.head
#print axioms A211384Rounding.SingleTwin.price
#print axioms A211384Rounding.SingleTwin.flex_last
