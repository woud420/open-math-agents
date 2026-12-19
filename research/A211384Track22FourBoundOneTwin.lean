import A211384Track22FourBoundOneTwinFive

/-!
# Residue control above the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SingleTwin (n b p A t : Nat) extends SingleSet n b p A where
  trial : SpreadTrial n b (p*A) t 0
  large : 10000≤t
  bound : p≤t
  later : ∀ q r, Factor A q → Factor A r → p<q → q<r → q%3=1

theorem SingleTwin.step (f : SingleTwin n b p A t)
    (hd : Removed p A d) (hy : Removed p A y) (hl : d<y) (ht : t≤d) :
    halfQ (p*d)^2≤b^2*halfQ (p*y) ∧ (p*y)%3=1 := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ : p*y<p*A := Nat.mul_lt_mul_of_pos_left (hy.lt f.pos) (by omega)
  have h₃ : 2*t≤p*d := Nat.mul_le_mul (by omega) ht
  have h₄ := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<p)
  have hy' := Nat.mul_dvd_mul_left p hy.dvd
  have he : (p*y)%3=1 := by
    obtain ⟨r,hr,_,he⟩ := hd
    obtain ⟨q,hq,hne,hf⟩ := hy
    have hq' : Factor A q := ⟨hq,⟨y,hf⟩⟩
    have h₅ := f.first q ⟨hq,Nat.dvd_mul_left_of_dvd hq'.dvd p⟩
    have hv := f.later q r hq' ⟨hr,⟨d,he⟩⟩ (by omega) (by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d h)
        (Nat.mul_lt_mul_of_pos_left hl (by have := hq.large;omega))
      omega)
    have := f.trial.one
    rwa [hf,Nat.mul_left_comm,Nat.mul_mod,hv,Nat.one_mul,Nat.mod_mod] at this
  have h₅ : 6*d<y := by
    apply Nat.lt_of_not_ge
    intro hh
    have := f.trial.multiple (Nat.mul_dvd_mul_left p hd.dvd) hy' h₂ h₃ (by omega) hl hh
    omega
  have h₆ := Nat.mul_le_mul_left p (show 6*d+1≤y from h₅)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p] at h₆
  have hv := f.part hy' (by omega)
  exact ⟨f.before.single_half_square (by omega) (by omega) hv.2.1
    (f.trial.third hy' (by omega) h₂ he) hv.2.2,he⟩

theorem SingleTwin.last (f : SingleTwin n b p A t) (hd : Removed p A d)
    (ht : t≤d) (hh : 2^m<p) :
    halfQ (p*d)^m≤b^(m+1)*Q p A := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := f.top hd (by omega)
  have h₃ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  obtain ⟨i,hi,ho,hl,hu⟩ := odd_above (by omega : 0<(p*d+1)/2) (by omega : 0<(A+1)/2)
  have hv := f.part (Nat.dvd_mul_left A p) (by omega)
  have h₄ := f.before.fo_compress (by omega : 1<(p*d+1)/2) (by decide : 0<2) hi
    (.inr ho) hl (by omega) (by omega : A≤2*((A+1)/2)) hv.2.1 hv.2.2
  have hh' := Nat.mul_le_mul_right A (show 2^m+1≤p from hh)
  rw [Nat.add_mul,Nat.one_mul] at hh'
  have := f.bound
  have h₅ := f.before.single_put (by omega : 10000≤A)
    (by rw [Nat.mul_add,Nat.mul_one];omega : 2^m*(A+1)≤p*A) f.low.2.1 f.low.2.2
  have h₆ : halfQ A^m≤b*Q p A := by
    apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
    rwa [Nat.mul_assoc,quot]
  apply Nat.le_trans (Nat.pow_le_pow_left h₄ m)
  rw [Nat.mul_pow,Nat.pow_succ,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h₆

end A211384Rounding
#print axioms A211384Rounding.SingleTwin.step
#print axioms A211384Rounding.SingleTwin.last
