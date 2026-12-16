import A211384GrowthTripleAnchorChain

/-!
# A prime-scale obstruction over odd bases for every squarefree 2qr
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

private theorem prime_floor (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) (he : ¬Decrease (2*(2*q*r))) : 46≤q ∧ 1119≤r := by
  obtain ⟨hq',hr',_⟩ := twin_choice hq hr hq₀ hqr hv he
  refine ⟨?_,hr'⟩
  by_contra! h
  apply he
  apply small_cost Nat.prime_two hq hr hq₀ (by omega) hv
  have h₀ : q=29 ∨ q=31 ∨ q=37 ∨ q=41 ∨ q=43 := by
    interval_cases q <;> first | omega | (exfalso; revert hq;decide)
  rcases h₀ with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem anchored_row (he : ¬Decrease N) (hh : ¬ShiftedLoss N q) (hr : r.Prime)
    (hqr : q≤r) (ho : ¬2∣x) (hc : ¬r∣x) (hl : 2*(r*x)<N) (ha : Anchored x k) :
    mult 2 r*mult 2 x*a (r*x) ≤ k*a (2*r*x) := by
  obtain ⟨d,hd,_,hod,hv,hk⟩ := ha
  exact (anchor_row he hh hr hqr hd hod hv ho hc hl).trans (Nat.mul_le_mul_right _ hk)

private theorem smooth_half (hk : 7*q≤10*s) (hl : 2*s+1<2*q)
    (ha : a (2*s+1)≤2*a (2*s)) : mult 2 q≤2*(mult 2 s*mult 2 (2*s+1)) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (show 0<s by omega))
    (pos _ (show 0<2*s+1 by omega)))
  calc
    _ = mult 2 q*a s*a (2*s+1) := by ring
    _ ≤ mult 2 q*a q*(2*a (2*s)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (increasing.monotone (by omega : s≤q))) ha
    _ ≤ a (2*(2*s+1))*(2*a (2*s)) := by
      rw [←mult_eq]
      exact Nat.mul_le_mul_right _ (increasing.monotone (by omega))
    _ = _ := by rw [mult_eq 2 (2*s+1),mult_eq 2 s];ring

theorem anchor_descent (hq : q.Prime) (hr : r.Prime) (hq₀ : 3≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) :
    Decrease (2*(2*q*r)) ∨ 46≤q ∧ ShiftedLoss (2*(2*q*r)) q := by
  by_cases he : Decrease (2*(2*q*r))
  · exact .inl he
  obtain ⟨hq',hr'⟩ := prime_floor hq hr hq₀ hqr hv he
  refine .inr ⟨hq',?_⟩
  by_contra hh
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have ht₀ := Nat.mul_le_mul_right r (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le)
  have hq₁ := Nat.mul_le_mul_left (2*q) hr.two_le
  have hw := double_floor (small he) (show 500≤2*q*r-1 by omega) (by omega)
  obtain ⟨H,hH,h⟩ := even_upper hq hr hq₀ hv (by omega) (L:=1)
    (by rw [mul_one];exact modulus_product Nat.prime_two hq hr)
  have h₀ : H=1 := by omega
  rw [h₀,one_mul,mul_one] at h
  obtain ⟨t,hc,ho,hi,hj,ht,hta⟩ := anchor_third hq' hr' he (by omega)
  obtain ⟨s,hs,hk,hl,ha,hsa,hya⟩ := anchor_half he (by omega) hq'
  have h₁ := anchored_row he hh hq le_rfl ho hc (by
    rw [mul_assoc 2 q]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (show t<2*r by omega) hq.pos)
      (by decide) |>.trans_eq (by ring)) hta
  rw [mul_comm (mult 2 q),mul_comm q t,mul_right_comm 2 q t] at h₁
  have h₂ : 2*(r*(2*s+1)) < 2*(2*q*r) := by
    rw [mul_comm r]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hl hr.pos) (by decide)
  have h₃ := anchored_row he hh hr hqr.le hs (fun h' => by
    have := Nat.le_of_dvd (show 0<s by omega) h';omega)
    ((Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (show s<2*s+1 by omega) hr.pos) (by decide)).trans h₂) hsa
  have h₄ : ¬r∣2*s+1 := by
    intro h'
    obtain ⟨d,hd,hd',_,hdv,_⟩ := hya
    obtain ⟨m,hm⟩ := hdv
    have hm₁ : 1< m := by
      by_contra! h''
      have := Nat.mul_le_mul_left d h''
      omega
    rcases hr.dvd_mul.mp (hm ▸ h' : r∣d*m) with h''|h''
    · have := Nat.mul_le_mul_left d hm₁
      have := Nat.le_of_dvd (show 0<d by omega) h''
      omega
    have := Nat.mul_le_mul_right m hd
    have := Nat.le_of_dvd (show 0< m by omega) h''
    omega
  have h₅ := anchored_row he hh hr hqr.le (by omega) h₄ h₂ hya
  exact ht.not_ge (anchor_chain (by omega) hr' (by omega) he hi hj hk hl
    (smooth_half hk hl ha) h h₁ h₃ h₅)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.anchor_descent
