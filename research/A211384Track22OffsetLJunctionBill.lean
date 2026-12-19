import A211384Track22OffsetLJunctionTrial

/-!
# Pricing the charges preceding and following a short gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem OffJunction.step (f : OffJunction n b p A t)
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


theorem OffJunction.back (f : OffJunction n b p A t)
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

theorem OffJunction.final (f : OffJunction n b p A t)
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

theorem OffJunction.top_bill (f : OffJunction n b p A t)
    (g : SoloRate p k j m) (ht : t≤A) (hx : 30001≤A) : halfQ A^m≤b^(m+1)*Q p A := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := f.bound
  have h₃ := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
  rw [Nat.mul_assoc,quot]
  rcases g.fit with he|⟨rfl,rfl⟩
  · have h₄ := Nat.mul_le_mul_right A (show 2^m+1≤p from he)
    rw [Nat.add_mul,Nat.one_mul] at h₄
    have h₅ := f.before.single_put (by omega : 10000≤A)
      (by rw [Nat.mul_add,Nat.mul_one];omega : 2^m*(A+1)≤p*A) f.low.2.1 f.low.2.2
    exact Nat.le_trans h₅ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have he' : A%3=1 := (row_inverse f.trial.one).symm.trans f.res
  have hv := f.trial.third (Nat.dvd_mul_left A 31) ht (lt_index f.prime.large f.pos) he'
  have h₄ : halfQ A*a A≤b*a (3*((A+1)/2)*2) := by
    have he := f.before.scale twoPrime (by omega : 1<(A+1)/2) (by decide : 0<3)
      (.inr (by decide)) (by have := f.low.2.1;omega)
    have hh := Nat.mul_le_mul he (term_mono (by omega : A≤3*((A+1)/2)))
    rw [quot,Nat.mul_comm 2] at hh
    exact Nat.le_trans hh (Nat.le_mul_of_pos_left _ h₃)
  have h₅ := f.before.flex_pack (by omega : 10000≤(A-1)/3) (by omega : A=3*((A-1)/3)+1)
    hv (by omega : 2*A≤3*((A+1)/2)*2) (m:=3) (by omega) f.low.2.1
  have h₆ := Nat.mul_le_mul_right (a (31*A)) f.low.2.2
  rw [quot] at h₆
  rw [Nat.pow_succ (halfQ A) 4,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₄)
  rw [Nat.mul_left_comm,Nat.pow_succ' (m:=b) (n:=5),Nat.mul_assoc b,Nat.pow_succ b 4,Nat.mul_assoc (b^4)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₆))

theorem OffJunction.bill (f : OffJunction n b p A t) (g : SoloRate p k j m)
    (hd : Removed p A d) (ht : t≤d) :
    Q p d≤b^(2*m)*halfQ (p*d)^(j+1) ∧
    ((p*d)%3=1 → Q p d≤b^(2*m)*halfQ (p*d)^(k+1)) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  obtain ⟨h₃,h₄,hn⟩ := f.part_pair hd.dvd (by omega)
  have h₅ := Nat.mul_le_mul_right d h₀
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) h₃
  constructor
  · have hv := f.before.single_cube (by omega : 10000≤d) (by omega) hn h₃ h₄
      (Nat.mul_le_mul_right _ g.three)
    rw [←quot p] at hv
    apply Nat.le_trans (Nat.le_of_mul_le_mul_right hv (positive (by omega)))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
  intro he
  have hh := f.trial.third (Nat.mul_dvd_mul_left p hd.dvd) (by omega)
    (Nat.mul_lt_mul_of_pos_left (hd.lt f.pos) (by omega)) he
  apply Nat.le_trans (f.before.twin_upper (by omega) h₀ g.five hn h₃ h₄ hh)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.OffJunction.step
#print axioms A211384Rounding.OffJunction.back
#print axioms A211384Rounding.OffJunction.final
#print axioms A211384Rounding.OffJunction.top_bill
#print axioms A211384Rounding.OffJunction.bill
