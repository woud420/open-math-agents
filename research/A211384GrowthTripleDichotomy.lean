import A211384GrowthTripleGeometry

/-!
# A prior failure of balance, or a small earlier doubling quotient
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


/-- Failure of the lower bound for one of the earlier triples in the two shifts. -/
def ShiftLoss (p q r : ℕ) : Prop :=
  ∃ k x y z, (k=2 ∨ k=3) ∧ Window p q r k x y z ∧ y≤2*r ∧ ¬Balanced x y z

theorem small_row (hp : p.Prime) (hq : q.Prime) (hp₀ : 3≤p) (h : p<q) (hr : 136≤r)
    (h₀ : p≠3 ∨ q≠7)
    (ht : a (2*(p*q*r))*singles p q r ≤ H*A211384Short.Triple.overlap p q r*pairs p q r)
    (hb : ¬ShiftLoss p q r) (h₂ : Strong 2 p r 2) (h₃ : Strong 3 p r 1) :
    a (3*r) ≤ 24*H^2*a (3*r/2) := by
  obtain ⟨x,y,z,hw,hy⟩ := two_shift hp hq hp₀ h hr
  obtain ⟨u,v,w,hw',hv⟩ := three_shift hp hq hp₀ h hr h₀
  have h₁ := hw.limit_row hp.pos hq.pos (by omega)
    (Classical.byContradiction fun hh => hb ⟨2,x,y,z,.inl rfl,hw,by omega,hh⟩) h₂ ht
  have h₄ := hw'.limit_row hp.pos hq.pos (by omega)
    (Classical.byContradiction fun hh => hb ⟨3,u,v,w,.inr rfl,hw',hv,hh⟩) h₃ ht
  have h₅ := h₁.trans (Nat.mul_le_mul_left _ (increasing.monotone (show y≤3*r/2 by omega)))
  rw [show a 2=3 by decide] at h₅
  rw [show a 3=4 by decide] at h₄
  exact h₄.trans ((Nat.mul_le_mul_left _ ((increasing.monotone hv).trans h₅)).trans_eq
    (by ring))

theorem pair_upper (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r) ≤ H*M (p*q*r)) :
    a (2*(p*q*r))*singles p q r ≤ (2*H)*A211384Short.Triple.overlap p q r*pairs p q r := by
  have h := Nat.le_of_dvd (Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r))
    (modulus_product hp hq hr)
  rw [mult_eq 2,hv]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha)).trans (by
    rw [show 2*(H*M (p*q*r))*singles p q r=2*H*(M (p*q*r)*singles p q r) by ring]
    exact (Nat.mul_le_mul_left _ h).trans_eq (by ring))

theorem large_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h : p<q) (h' : q<r)
    (hv : mult 2 (p*q*r)=2) : 136≤r := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have h₂ := low_double (by omega) hv
  by_contra! hh
  have := Nat.mul_le_mul (Nat.mul_le_mul (show p≤133 by omega)
    (show q≤134 by omega)) (show r≤135 by omega)
  omega

theorem drop_alternatives (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 3≤p) (h : p<q) (h' : q<r) (h₀ : p≠3 ∨ q≠7)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    ShiftLoss p q r ∨ ¬Strong 2 p r 2 ∨ ¬Strong 3 p r 1 ∨
    mult 2 (3*r/2) ≤ 384 := by
  by_cases hh : ShiftLoss p q r
  · exact .inl hh
  right
  by_cases h₂ : Strong 2 p r 2
  · right
    by_cases h₃ : Strong 3 p r 1
    · right
      have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
      have h₄ := large_r hp hq hr h h' hv
      have h₅ : a (p*q*r)≤2*M (p*q*r) := by
        rcases (drop_two h₁ hv hw).2.1 with ha|ha <;> omega
      have h₆ := small_row hp hq hp₀ h h₄ h₀ (pair_upper hp hq hr hv h₅) hh h₂ h₃
      apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<3*r/2))
      rw [←mult_eq]
      exact (increasing.monotone (show 2*(3*r/2)≤3*r by omega)).trans h₆
    exact .inl h₃
  exact .inl h₂

theorem middle_seed (hd : 204≤d) (hu : d≤500) :
    96*a d<a (2*d) :=
  sampleCover_sound (δ:=0) (xs:=[217,239,267,301,349,413,500]) (by decide +kernel) hd hu

theorem alternatives (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 3≤p) (h : p<q) (h' : q<r) (hv : mult 2 (p*q*r)=2) :
    Decrease (2*(p*q*r)) ∨ ShiftLoss p q r ∨ ¬Strong 2 p r 2 ∨ ¬Strong 3 p r 1 := by
  by_contra! hh
  obtain ⟨he,hb,h₂,h₃⟩ := hh
  have h₀ : p≠3 ∨ q≠7 := by
    by_contra! h₀
    exact he (family hp hq hr h hv (.inr (.inl ⟨h₀.1,by omega⟩)))
  have hr' := large_r hp hq hr h h' hv
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr'
  have ha : a (p*q*r)≤1*M (p*q*r) := by rw [one_mul,(reset he (by omega) hv).1]
  have h₁ := small_row hp hq hp₀ h hr' h₀ (pair_upper hp hq hr hv ha) hb h₂ h₃
  have hl : 2*(3*r/2)<2*(p*q*r) := by
    have := Nat.mul_le_mul_right r (Nat.mul_le_mul hp.two_le hq.two_le)
    omega
  have ht : 96*a (3*r/2)<a (2*(3*r/2)) := by
    by_cases hm : 3*r/2≤500
    · exact middle_seed (by omega) hm
    have := Nat.mul_le_mul_right (a (3*r/2)) (double_floor (small he) (by omega) hl)
    rw [←mult_eq] at this
    have := pos _ (by omega : 0<3*r/2)
    omega
  exact ht.not_ge ((increasing.monotone (show 2*(3*r/2)≤3*r by omega)).trans h₁)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.small_row
#print axioms A211384GrowthTriple.pair_upper
#print axioms A211384GrowthTriple.large_r
#print axioms A211384GrowthTriple.drop_alternatives
#print axioms A211384GrowthTriple.middle_seed
#print axioms A211384GrowthTriple.alternatives
