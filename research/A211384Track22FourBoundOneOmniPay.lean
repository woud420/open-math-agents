import A211384Track22FourBoundOneOmniTail

/-!
# Combining the exceptional terminal quotient with the preceding good one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleInter.bill (f : SingleInter n b p A t) (g : OmniRate p k j m)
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
  have hh := f.third hd ht he
  apply Nat.le_trans (f.before.twin_upper (by omega) h₀ g.cap hn h₃ h₄ hh)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))


theorem SingleInter.last_bill (f : SingleInter n b p A t) (g : OmniRate p k j m)
    (hd : Removed p A d) (ht : t≤d) : Q p d≤b^(2*m)*halfQ A^(k+1) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  obtain ⟨h₃,h₄,hn⟩ := f.part_pair hd.dvd (by omega)
  have h₅ := f.top hd (by omega)
  have hv := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) h₃
  have hi := f.part (Nat.dvd_mul_left A p) (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by have := g.small;omega)
  have hh := f.before.single_half (by omega) hv h₅ hi.2.1 h₃ h₄ hi.2.2
    (Nat.mul_le_mul_right _ g.cap)
  rw [←quot p] at hh
  apply Nat.le_trans (Nat.le_of_mul_le_mul_right hh (positive (by omega)))
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

theorem SingleInter.top_bill (f : SingleInter n b p A t) (fit : 2^m<p) (ht : t≤A) :
    halfQ A^m≤b*Q p A := by
  have h₀ := f.bound
  have h₁ := f.large
  have := fit
  have h₂ := Nat.mul_le_mul_right A (show 2^m+1≤p from fit)
  rw [Nat.add_mul,Nat.one_mul] at h₂
  have hh := f.before.single_put (by omega : 10000≤A)
    (by rw [Nat.mul_add,Nat.mul_one];omega : 2^m*(A+1)≤p*A) f.low.2.1 f.low.2.2
  apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
  rwa [Nat.mul_assoc,quot]


theorem SingleInter.end_bill (f : SingleInter n b p A t) (g : OmniRate p k j m)
    (hz : Removed p A z) (ht : t≤z) : halfQ A^(k+1)*Q p z≤b^(2*m+1)*Q p A := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have h₃ := g.small
  have h₄ := f.bound
  obtain ⟨h₅,h₆,hn⟩ := f.part_pair hz.dvd (by omega)
  have h₇ := f.top hz (by omega)
  have hv := Nat.mul_le_mul_right z h₀
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) h₅
  have hi := f.part (Nat.dvd_mul_left A p) (by omega)
  have hw : 5^(k-2+1)*(2*z)=10*(5^(k-2)*z) := by
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (5^(k-2)) 2,←Nat.mul_assoc]
  rcases g.endgame with he|he|⟨he,hh⟩
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (f.last_bill g hz ht))
    rw [Nat.mul_left_comm,←Nat.pow_add,←Nat.two_mul,Nat.pow_succ b (2*m),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (f.top_bill he (by omega))
  · have h₈ := Nat.mul_le_mul_right z (show 5*p+1≤240*5^(k-2) from he)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at h₈
    obtain ⟨y,hy,hy',hh,ha⟩ := f.before.off_five_five (by omega) h₇
      (by rw [hw];omega : 5*(p*z)+100≤24*(5^(k-2+1)*(2*z))) hi.2.1 hi.2.2
    apply Nat.le_trans (f.before.omni_piece (by omega) h₀ h₇ f.low.2.1 h₃ h₅ h₆ hi.2.2 f.low.2.2
      hy hy' hh ha (f.before.omni_pack_three g.baseRoom (by omega) (by omega) f.low.2.1))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
  have h₈ := Nat.mul_le_mul_right z he
  rw [Nat.mul_assoc] at h₈
  obtain ⟨y,hy,hy',ha⟩ := f.before.off_five_seven (by omega) h₇ hi.2.1 hi.2.2
  apply Nat.le_trans (f.before.omni_piece (by omega) h₀ h₇ f.low.2.1 h₃ h₅ h₆ hi.2.2 f.low.2.2
    hy (by rw [hw];omega) (by omega) ha (f.before.omni_pack_five hh (by omega) (by omega) f.low.2.1))
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.SingleInter.bill
#print axioms A211384Rounding.SingleInter.last_bill
#print axioms A211384Rounding.SingleInter.top_bill
#print axioms A211384Rounding.SingleInter.end_bill
