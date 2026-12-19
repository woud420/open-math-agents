import A211384Track22FourBoundOneSoloRate

/-!
# Passing one exceptional center of residue two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SingleSolo (n b p A t : Nat) extends SingleSet n b p A where
  trial : SpreadTrial n b (p*A) t 0
  large : 10000≤t
  bound : p≤t
  res : p%3=1
  later : ∀ d z y, Removed p A d → Removed p A z → Removed p A y → d<z → z<y →
    (p*z)%3=1 ∨ (p*y)%3=1

theorem SingleSolo.step (f : SingleSolo n b p A t)
    (hd : Removed p A d) (hy : Removed p A y) (hl : d<y) (ht : t≤d) (he : (p*y)%3=1) :
    halfQ (p*d)^2≤b^2*halfQ (p*y) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ : p*y<p*A := Nat.mul_lt_mul_of_pos_left (hy.lt f.pos) (by omega)
  have h₃ : 2*t≤p*d := Nat.mul_le_mul (by omega) ht
  have h₄ := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<p)
  have hy' := Nat.mul_dvd_mul_left p hy.dvd
  have h₅ : 6*d<y := by
    apply Nat.lt_of_not_ge
    intro hh
    have := f.trial.multiple (Nat.mul_dvd_mul_left p hd.dvd) hy' h₂ h₃ (by omega) hl hh
    omega
  have h₆ := Nat.mul_le_mul_left p (show 6*d+1≤y from h₅)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p] at h₆
  have hv := f.part hy' (by omega)
  exact f.before.single_half_square (by omega) (by omega) hv.2.1
    (f.trial.third hy' (by omega) h₂ he) hv.2.2


theorem SingleSolo.back (f : SingleSolo n b p A t)
    (hd : Removed p A d) (hy : Removed p A y) (hl : d<y) (ht : t≤d) :
    halfQ (p*d)≤b*halfQ (p*y) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := Nat.mul_le_mul_left p (f.separate hd hy hl).1
  rw [Nat.mul_add,Nat.mul_left_comm] at h₂
  have h₃ := Nat.le_mul_of_pos_left 100 (by omega : 0<p)
  have h₄ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  obtain ⟨i,hi,ho,hv,h₅⟩ := odd_above (by omega : 0<(p*d+1)/2) (by omega : 0<(p*y+1)/2)
  obtain ⟨_,hf,hn⟩ := f.part_pair hy.dvd (by omega)
  exact f.before.fo_compress (by omega : 1<(p*d+1)/2) (by decide : 0<2) hi
    (.inr ho) hv (by omega) (by omega : p*y≤2*((p*y+1)/2)) hn hf

theorem SingleSolo.final (f : SingleSolo n b p A t)
    (hd : Removed p A d) (ht : t≤d) : halfQ (p*d)^2≤b^2*halfQ A := by
  have h₀ := f.lo
  have h₁ := f.large
  obtain ⟨r,hr,he,hf⟩ := hd
  have h₃ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd ⟨d,hf⟩ p⟩
  have he' : A%3=1 := (row_inverse f.trial.one).symm.trans f.res
  have hm := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have hj := lt_index f.prime.large f.pos
  have hh := f.top (d:=d) ⟨r,hr,he,hf⟩ (by omega)
  have hc := f.trial.third (Nat.dvd_mul_left A p) (by omega) hj he'
  have hv := f.part (Nat.dvd_mul_left A p) (by omega)
  have h₄ : 6*p<r := by
    apply Nat.lt_of_not_ge
    intro h
    have := f.trial.multiple (k:=d) (p:=p) (q:=r)
      (by rw [Nat.mul_comm];exact Nat.mul_dvd_mul_left p (by rw [hf];exact Nat.dvd_mul_left ..))
      (by rw [Nat.mul_comm,←hf];exact Nat.dvd_mul_left ..)
      (by rwa [Nat.mul_comm,←hf])
      (by rw [Nat.mul_comm d p];exact Nat.mul_le_mul (by omega) ht)
      (by omega) (by omega) h
    rw [Nat.mul_comm,←hf] at this
    omega
  have := Nat.mul_le_mul_right d (show 6*p+1≤r from h₄)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
  exact f.before.single_half_square (by omega) (by omega) hv.2.1 hc hv.2.2

end A211384Rounding
#print axioms A211384Rounding.SingleSolo.step
#print axioms A211384Rounding.SingleSolo.back
#print axioms A211384Rounding.SingleSolo.final
