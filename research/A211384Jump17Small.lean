import A211384Jump17Short

/-!
# Shortened intervals at small prime pairs
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m : ℕ}

private theorem choose_odd (hp : p.Prime) (hq : q.Prime) (hp' : 3≤p)
    (hq' : 11≤q) (ho : p<q) (hu : q<64) :
    ∃ x y : ℕ, ¬2∣x ∧ ¬2∣y ∧ 3*p≤2*x ∧ 4*p≤3*y ∧
      x*((q+1)/2)*2<2*p*q ∧ y*((q+2)/3)*3<2*p*q := by
  have cert : ∀ i j : Fin 64, i.val.Prime → j.val.Prime → 3≤ i.val →
      11≤ j.val → i.val<j.val →
      let x := 2*((3*i.val+1)/4)+1
      let y := 2*((2*i.val+1)/3)+1
      ¬2∣x ∧ ¬2∣y ∧ 3*i.val≤2*x ∧ 4*i.val≤3*y ∧
      x*((j.val+1)/2)*2<2*i.val*j.val ∧ y*((j.val+2)/3)*3<2*i.val*j.val := by decide +kernel
  exact ⟨2*((3*p+1)/4)+1,2*((2*p+1)/3)+1,cert ⟨p,by omega⟩ ⟨q,hu⟩ hp hq hp' hq' ho⟩

theorem odd_cases (hp : p.Prime) (hq : q.Prime) (hp' : 3≤p)
    (hq' : 11≤q) (ho : p<q) (hu : q<64)
    (hm : 2500000<p*q*r) (he : ¬Decrease (2*(p*q*r))) (h : Cap p q r 262143) : False := by
  have h₀ : 12000≤p*r := by
    have := Nat.mul_le_mul_left (p*r) hu.le
    rw [mul_right_comm] at this
    omega
  have hr : 1<r := by
    by_contra! hh
    have := Nat.mul_le_mul (Nat.mul_le_mul (ho.le.trans hu.le) hu.le) hh
    omega
  have hπ : ¬2∣p := by have := hp.eq_two_or_odd;omega
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃,h₄⟩ := choose_odd hp hq hp' hq' ho hu
  have h₅ := A211384Jump17.interval he h hp.pos hr (l:=2) (by decide)
    (x:=x) (y:=(q+1)/2) (by omega) (by omega) (.inl hπ) (.inl hx)
    (by rw [←mul_assoc 2,←mul_assoc 2];exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (by rw [←mul_assoc 2,←mul_assoc 2];exact Nat.mul_lt_mul_of_pos_right h₃ (by omega))
    (by omega)
  have h₆ := A211384Jump17.interval he h hp.pos hr (l:=3) (by decide)
    (x:=y) (y:=(q+2)/3) (by omega) (by omega) (.inl hπ) (.inl hy)
    (by rw [←mul_assoc 2,←mul_assoc 2];exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (by rw [←mul_assoc 2,←mul_assoc 2];exact Nat.mul_lt_mul_of_pos_right h₄ (by omega))
    (by omega)
  refine clash he h₅ h₆ ?_ (Nat.mul_le_mul_right _ (by omega)) ?_ ?_
  · rw [mul_comm p, mul_assoc];omega
  · rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [←mul_assoc 2,←mul_assoc 2]
  have hh : y*3 ≤ y*((q+2)/3)*3 :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  exact Nat.mul_lt_mul_of_pos_right (hh.trans_lt h₄) (by omega)

theorem binary_cases (hq : q.Prime) (ho : 2<q) (h₅ : q≠5) (h₁₁ : q≠11)
    (hr : 12000≤r) (he : ¬Decrease (2*(2*q*r))) (h : Cap 2 q r 262143) : False := by
  let l := 2*((q+2)/6)+1
  have hq' := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hl : 0 < l ∧ q≤3*l ∧ 9*l<4*q ∧ 2*l<q := by
    by_cases hq₀ : 15≤q
    · unfold l;omega
    unfold l
    interval_cases q <;> omega
  have h₁ := A211384Jump17.interval he h (by decide) (by omega) (l:=l) hl.1
    (x:=3) (y:=3) (by decide) (by decide) (.inr (by unfold l;omega)) (.inl (by decide))
    (by rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    (by rw [←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    hl.2.1
  have he' : ¬Decrease (2*(q*2*r)) := by rwa [mul_comm q 2]
  have h₂ := A211384Jump17.single he' h.swap hq.pos (by decide) (by omega)
    (x:=2*q-1) (by omega) (.inl (by omega)) (by
      rw [mul_comm q 2,←mul_assoc 2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  refine clash he h₁ h₂ (hr.trans (Nat.le_mul_of_pos_left _ (by omega)))
    (Nat.mul_le_mul_right _ (by omega)) ?_ ?_
  · rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
  rw [←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end A211384Jump17
#print axioms A211384Jump17.odd_cases
#print axioms A211384Jump17.binary_cases
