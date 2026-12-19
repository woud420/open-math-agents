import A211384Track22FourBoundOneDualRate

/-!
# Both rows force a sixfold gap when the least prime is two modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SingleBaseTwo (n b p A t : Nat) extends SingleSet n b p A where
  trial : SpreadTrial n b (p*A) (t/2) 0
  large : 100000≤t
  bound : p≤t
  res : p%3=2

structure SingleDual (n b p A t : Nat) extends SingleBaseTwo n b p A t where
  once : ∀ d y, Removed p A d → Removed p A y → d<y → (p*d)%3=1 ∨ (p*y)%3=1


theorem SingleBaseTwo.space (f : SingleBaseTwo n b p A t)
    (hd : Removed p A d) (hy : Removed p A y) (hl : d<y) (ht : t≤d) : 6*d<y := by
  have hp := f.lo
  obtain ⟨q,r,u,hq,hr,hq',hr',hu,he,hf,hg⟩ := hd.common hy f.pos hl
  have h₀ : A=r*(q*u) := by rw [hg,he,Nat.mul_comm]
  have hi := Nat.lt_of_mul_lt_mul_right (by rw [←he,←hf];exact hl : q*u<r*u)
  have hv := f.avoid q r u hq hr hq' hr' hi h₀
  have hh : u∣d := by rw [he];exact Nat.dvd_mul_left ..
  have hh' : u∣y := by rw [hf];exact Nat.dvd_mul_left ..
  have hd' := Nat.dvd_mul_left_of_dvd hd.dvd p
  have hy' := Nat.dvd_mul_left_of_dvd hy.dvd p
  have h₁ := Nat.mul_dvd_mul_left p hd.dvd
  have h₂ := Nat.mul_dvd_mul_left p hy.dvd
  have h₃ := lt_index f.prime.large f.pos
  have h₄ := Nat.mul_lt_mul_of_pos_left (hy.lt f.pos) (by omega : 0<p)
  have h₅ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have h₆ := hy.lt f.pos
  apply Nat.lt_of_not_ge
  intro he'
  have hs := f.trial.multiple (k:=u) (p:=q) (q:=r) (by rwa [Nat.mul_comm,←he])
    (by rwa [Nat.mul_comm,←hf]) (by rw [Nat.mul_comm,←hf];omega)
    (by rw [Nat.mul_comm u q,←he];omega) (by omega) hi
    (Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc,←hf,←he];exact he') hu)
  rw [Nat.mul_comm,←hf] at hs
  have ht' := f.trial.multiple h₁ h₂ h₄ (by omega) (by omega) hl he'
  rw [Nat.mul_mod,f.res,hs] at ht'
  omega

theorem SingleBaseTwo.third (f : SingleBaseTwo n b p A t)
    (hy : Removed p A y) (ht : t≤y) (he : (p*y)%3=1) :
    Q 2 ((p*y-1)/3)≤b := by
  have h₀ := f.lo
  have h₁ := Nat.le_mul_of_pos_left y (by omega : 0<p)
  exact f.trial.third (Nat.mul_dvd_mul_left p hy.dvd) (by omega)
    (Nat.mul_lt_mul_of_pos_left (hy.lt f.pos) (by omega)) he

theorem SingleBaseTwo.step (f : SingleBaseTwo n b p A t)
    (hd : Removed p A d) (hy : Removed p A y) (hl : d<y) (ht : t≤d) (he : (p*y)%3=1) :
    halfQ (p*d)^2≤b^2*halfQ (p*y) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := Nat.mul_le_mul_left p (show 6*d+1≤y from f.space hd hy hl ht)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p] at h₂
  have h₃ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  obtain ⟨_,hc,hn⟩ := f.part_pair hy.dvd (by omega)
  exact f.before.single_half_square (by omega) (by omega) hn
    (f.third hy (by omega) he) hc

end A211384Rounding
#print axioms A211384Rounding.SingleBaseTwo.space
#print axioms A211384Rounding.SingleBaseTwo.third
#print axioms A211384Rounding.SingleBaseTwo.step
