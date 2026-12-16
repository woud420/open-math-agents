import A211384OddTripleEarlier

/-!
# Odd prime decreases above a specified base
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

def Below (N r : ℕ) : Prop :=
  ∃ s t z, s.Prime ∧ t.Prime ∧ ¬2∣s ∧ ¬2∣t ∧ t≠s ∧ r∣z ∧ ¬2∣z ∧
    1<z ∧ s*(t*z)<N ∧ mult s (t*z) < mult s z

theorem OddDecrease.below (hp : p.Prime) (hq : q.Prime)
    (ho : ¬2∣p) (ho' : ¬2∣q) (h : OddDecrease p q r) :
    Below (2*(p*q*r)) r := by
  obtain ⟨s,t,z,hs,ht,ht',h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  rcases hs with rfl|rfl
  · exact ⟨_,_,_,hp,ht,ho,ht',h₀,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨_,_,_,hq,ht,ho',ht',h₀,h₁,h₂,h₃,h₄,h₅⟩

theorem reverse (hd : 0<d) (hy : 0<y)
    (h : mult x (y*d) < mult x d) : mult y (x*d) < mult y d := by
  apply Nat.lt_of_mul_lt_mul_right (a:=mult x d)
  rw [cross_mul hd y x, mul_comm (mult y d)]
  exact Nat.mul_lt_mul_of_pos_right h (hy.trans_le (mult_lower hd y))

theorem odd_super (he : ¬Below N r) (hr : r∣d) (hd : 1<d)
    (hx : 0<x) (hy : 0<y) (ho : ¬2∣x*y*d) (hl : x*y*d<N)
    (hc : ∀ t, t.Prime → t∣x → ¬t∣y) :
    a (x*d)*a (y*d) ≤ a (x*y*d)*a d := by
  have hd' : 0<d := by omega
  have hh : mult x d ≤ mult x (y*d) := by
    by_contra! h
    rw [mul_comm y] at h
    obtain ⟨t,u,ht,hu,h₁⟩ := local_drop hy h
    rw [mul_comm (d*u) t] at h₁
    have hu' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hu hy)
    have h₂ := reverse (Nat.mul_pos hd' hu') ht.pos h₁
    rw [mul_comm x] at h₂
    obtain ⟨s,v,hs,hv,h₃⟩ := local_drop hx h₂
    rw [mul_comm (d*u*v) s] at h₃
    have hv' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hv hx)
    have hz : t*(s*(d*u*v)) ∣ x*y*d := by
      rw [show t*(s*(d*u*v))=s*v*(t*u)*d by ring]
      exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hv hu) _
    have hz' : ¬2∣t*(s*(d*u*v)) := fun h => ho (h.trans hz)
    have ht' := (dvd_mul_right ..).trans hu
    have hs' := (dvd_mul_right ..).trans hv
    exact he ⟨t,s,d*u*v,ht,hs,fun h => hz' (dvd_mul_of_dvd_left h _),
      fun h => hz' (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _),
      fun h => hc t ht (h ▸ hs') ht',
      (hr.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
      fun h => hz' (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _),
      (hd.trans_le (Nat.le_mul_of_pos_right _ hu')).trans_le (Nat.le_mul_of_pos_right _ hv'),
      (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hx hy) hd') hz).trans_lt hl,h₃⟩
  have h := Nat.mul_le_mul_right (a (y*d)) (Nat.mul_le_mul_right (a d) hh)
  rwa [←mult_eq x d,mul_right_comm (mult x (y*d)),←mult_eq x,←mul_assoc x y] at h

end A211384OddTriple

#print axioms A211384OddTriple.odd_super
