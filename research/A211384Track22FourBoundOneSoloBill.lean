import A211384Track22FourBoundOneSolo

/-!
# Paying the exceptional price once and using the low third at the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleSolo.top_bill (f : SingleSolo n b p A t)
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

theorem SingleSolo.bill (f : SingleSolo n b p A t) (g : SoloRate p k j m)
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

theorem solo_pay {D E : Nat} (hx : 0<x) (hb : 0<b)
    (hc : D≤b^m*x^i) (hd : E≤b^m*x^j) (hl : i+j≤k) :
    D*E≤b^(m+m)*x^k := by
  apply Nat.le_trans (Nat.mul_le_mul hc hd)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (Nat.le_refl _)) (Nat.pow_le_pow_right hx hl)

end A211384Rounding
#print axioms A211384Rounding.SingleSolo.top_bill
#print axioms A211384Rounding.SingleSolo.bill
#print axioms A211384Rounding.solo_pay
