import A211384Track22FourOddStretch

/-!
# The two-stage quotient comparison in the squarefree case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure FoGrid (n b p q r s : Nat) : Prop where
  one : Q 2 r≤b
  two : Q 2 s≤b
  three : Q 2 (p*r)≤b
  four : Q 2 (p*s)≤b
  five : Q 2 (q*r)≤b
  six : Q 2 (q*s)≤b
  seven : Q 2 (r*s)≤b
  eight : Q 2 (p*(r*s))≤b
  nine : Q 2 (p*(q*s))≤b
  ten : Q 2 (q*(r*s))≤b
  last : Q 2 (p*(q*(r*s)))≤b
  below : 2*(p*(q*(r*s)))<n

theorem Prior.fo_grid (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hr : IsPrime r) (hs : IsPrime s) (hh : 7≤p) (hi : p<q) (hj : q<r) (hk : r<s)
    (hn : 2*(p*(q*(r*s)))<n) (hc : Q 2 (p*(q*(r*s)))≤b) : FoGrid n b p q r s := by
  have ho : ¬2∣p*(q*(r*s)) := by
    intro hd
    have := fix_three_dvd hq hr hs twoPrime
      ((twoPrime.coprime_of_not_dvd (odd_prime_not_even hp (by omega))).dvd_of_dvd_mul_left hd)
    omega
  have hok (d) (hd : 1<d) (hl : d∣p*(q*(r*s))) := Nat.le_trans (h.odd_divisor hd ho hl hn) hc
  have h₁ := Nat.le_mul_of_pos_left r (by omega : 0<p)
  have h₂ := Nat.le_mul_of_pos_left s (by omega : 0<p)
  have h₃ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₄ := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have h₅ := Nat.le_mul_of_pos_left s (by omega : 0<r)
  have h₆ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<p)
  have h₇ := Nat.le_mul_of_pos_left (q*s) (by omega : 0<p)
  have h₈ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hc,hn⟩
  · exact hok (r) (by omega) ⟨p*(q*s),by ac_rfl⟩
  · exact hok (s) (by omega) ⟨p*(q*r),by ac_rfl⟩
  · exact hok (p*r) (by omega) ⟨q*s,by ac_rfl⟩
  · exact hok (p*s) (by omega) ⟨q*r,by ac_rfl⟩
  · exact hok (q*r) (by omega) ⟨p*s,by ac_rfl⟩
  · exact hok (q*s) (by omega) ⟨p*r,by ac_rfl⟩
  · exact hok (r*s) (by omega) ⟨p*q,by ac_rfl⟩
  · exact hok (p*(r*s)) (by omega) ⟨q,by ac_rfl⟩
  · exact hok (p*(q*s)) (by omega) ⟨r,by ac_rfl⟩
  · exact hok (q*(r*s)) (by omega) ⟨p,by ac_rfl⟩

theorem FoGrid.balance (hg : FoGrid n b p q r s) (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hi : p<q) (hj : q<r) (hk : r<s)
    (hf : FixPlan p k m) (hu : 1000*(p*p)≤q) (hv : 1000*(p*p)*q≤r)
    (hm : a (p*(q*(r*s)))≤b*modulus (p*(q*(r*s)))) :
    Q p (q*s)≤b^(4*k+9)*Q p (q*r) := by
  have hp' := hp.large
  have hn := hg.below
  have h₁ := Nat.le_mul_of_pos_left s (by omega : 0<r)
  have h₂ := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have h₃ := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_left (r*s) (by omega : 0<q))
  have h₄ := h.fix_all_square hf hu (by omega : p<r*s) hn hg.seven hg.eight hg.ten hg.last
  have hv' := Nat.mul_le_mul_right s hv
  rw [Nat.mul_assoc _ q s] at hv'
  have h₅ := h.fo_stretch hf hv' (by omega) (by omega) hg.six hg.nine hg.seven hg.eight
  have h₆ := four_upper hp hq hr hs hm
  rw [Nat.pow_two] at h₄ h₅
  rw [Nat.mul_comm (Q p (r*s))] at h₆
  have ha := square_cancel (q_pos (by omega : 0<p) (by omega : 0<r*s)) h₄ h₆
  rw [←Nat.pow_succ,Nat.mul_comm (Q p (q*s))] at ha
  have hb := square_cancel (q_pos (by omega : 0<p) (by omega : 0<q*s)) h₅ ha
  rw [←Nat.pow_add,show 2*k+4+(2*k+5)=4*k+9 by omega] at hb
  exact hb

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_grid
#print axioms A211384Rounding.FoGrid.balance
