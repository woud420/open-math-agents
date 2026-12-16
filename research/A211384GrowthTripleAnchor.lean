import A211384GrowthTripleTwinLoss

/-!
# Reducing a loss to distinct odd primes over a nontrivial odd base
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

def ShiftedLoss (N q : ℕ) : Prop :=
  ∃ p r d : ℕ, p.Prime ∧ r.Prime ∧ 2<p ∧ q≤r ∧ p≠r ∧ 1<d ∧ ¬2∣d ∧
    2*(p*r*d)<N ∧ mult 2 (p*r*d)*mult 2 d < mult 2 (p*d)*mult 2 (r*d)

private theorem qm_pos (hd : 0<d) : 0< mult 2 d :=
  lt_of_lt_of_le (by decide) (mult_lower hd 2)

/-- Telescope along odd factors. -/
theorem shifted_mono (hh : ¬ShiftedLoss N q) (hr : r.Prime) (hqr : q≤r)
    (hd : 1<d) (hod : ¬2∣d) (hx : 0<x) (ho : ¬2∣x) (hc : ¬r∣x)
    (hl : 2*(x*r*d)<N) :
    mult 2 (x*d)*mult 2 (r*d) ≤ mult 2 (x*r*d)*mult 2 d := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x=1
    · rw [h,one_mul,one_mul,mul_comm]
    obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd h
    have ht' := Nat.pos_of_mul_pos_left (show 0<p*t by omega)
    have ht₀ : t<x := by rw [ht];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht'
    have ht₁ : t∣x := ht.symm ▸ dvd_mul_left _ _
    have h₀ := ih t ht₀ ht' (fun h => ho (h.trans ht₁)) (fun h => hc (h.trans ht₁))
      ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht₀.le))).trans_lt hl)
    have h₁ : mult 2 (p*(t*d))*mult 2 (r*(t*d)) ≤ mult 2 (p*r*(t*d))*mult 2 (t*d) := by
      by_contra! h₁
      have hr' : p∣x := ht.symm ▸ dvd_mul_right _ _
      have ho' : ¬2∣p := fun h => ho (h.trans hr')
      refine hh ⟨p,r,t*d,hp,hr,by have := hp.two_le; omega,hqr,?_,
        hd.trans_le (Nat.le_mul_of_pos_left _ ht'),?_,?_,h₁⟩
      · rintro rfl;exact hc hr'
      · exact fun h => (Nat.prime_two.dvd_mul.mp h).elim (fun h => ho (h.trans ht₁)) hod
      rw [show p*r*(t*d)=x*r*d by rw [ht];ring]
      exact hl
    rw [show p*(t*d)=x*d by rw [ht,mul_assoc],show r*(t*d)=t*r*d by ring,
      show p*r*(t*d)=x*r*d by rw [ht];ring] at h₁
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (qm_pos (Nat.mul_pos ht' (show 0<d by omega)))
        (qm_pos (Nat.mul_pos (Nat.mul_pos ht' hr.pos) (show 0<d by omega))))
    convert Nat.mul_le_mul h₁ h₀ using 1 <;> ring

theorem anchor_row (he : ¬Decrease N) (hh : ¬ShiftedLoss N q) (hr : r.Prime) (hqr : q≤r)
    (hd : 1<d) (hod : ¬2∣d) (hv : d∣x) (ho : ¬2∣x) (hc : ¬r∣x)
    (hl : 2*(r*x)<N) :
    mult 2 r*mult 2 x*a (r*x) ≤ mult 2 d*a (2*r*x) := by
  have hx : 0<x := by omega
  have hdr := mono_prime he Nat.prime_two hr.one_lt (show 0<d by omega) (.inr hod)
    (show 2*d*r<N by
      rw [show 2*d*r=2*(r*d) by ring]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hx hv))).trans_lt hl)
  obtain ⟨u,rfl⟩ := hv
  have ht : u∣d*u := dvd_mul_left ..
  have hh' := shifted_mono hh hr hqr hd hod (Nat.pos_of_mul_pos_left hx)
    (fun h => ho (h.trans ht)) (fun h => hc (h.trans ht))
    (show 2*(u*r*d)<N by convert hl using 1;ring)
  rw [mul_comm u d,show u*r*d=r*(d*u) by ring] at hh'
  rw [mul_comm d r] at hdr
  rw [mul_assoc 2 r,mult_eq 2 (r*(d*u))]
  have h₀ := (Nat.mul_le_mul_left (mult 2 (d*u)) hdr).trans hh'
  convert Nat.mul_le_mul_right (a (r*(d*u))) h₀ using 1 <;> ring

end A211384GrowthTriple
#print axioms A211384GrowthTriple.shifted_mono
#print axioms A211384GrowthTriple.anchor_row
