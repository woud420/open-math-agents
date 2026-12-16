import A211384GrowthTripleMain

/-!
# Extending the product comparison to base one
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}


theorem double_at_prime (hp : p.Prime) (ho : p≠2) : 3 ≤ mult 2 p := by
  have h₀ := hp.eq_two_or_odd.resolve_left ho
  have h₁ := (show 3∣a 2 by decide).trans (term_dvd (by omega : 2∣p-1))
  have h₂ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 p))
  rw [mult_eq 2 p] at h₂
  have h₃ := OMA.A211384.prime_increment p (by have := hp.two_le;omega) hp
  have h₄ := (Nat.prime_three.dvd_mul.mp h₂).resolve_right (by omega)
  exact Nat.le_of_dvd (by have := mult_lower hp.pos 2;omega) h₄

theorem even_row (he : ¬Decrease N) (hp : 0<p) (ho : ¬2∣p)
    (hd : 0<d) (hd' : 2∣d) (hl : p*d<N) :
    mult 2 p * (a p*a d) ≤ 3*a (p*d) := by
  obtain ⟨v,rfl⟩ := hd'
  have hv := Nat.pos_of_mul_pos_left hd
  have h := super he hp hv (by decide : 1<2) (.inl ho) (by convert hl using 1; ring)
  rw [mul_comm p 2,mul_comm v 2,show p*v*2=p*(2*v) by ring,
    show a 2=3 by decide,mult_eq 2 p] at h
  rw [←mul_assoc,mul_comm 3]
  exact h

theorem prime_order (he : ¬Decrease N) (hp : p.Prime) (hq : q.Prime)
    (ho : 2 < q) (hle : p ≤ q) (hl : p*q<N) :
    a p*a q ≤ a (p*q) := by
  by_cases hp₂ : p=2
  · rw [hp₂,show a 2=3 by decide,mult_eq]
    exact Nat.mul_le_mul_right _ (double_at_prime hq (by omega))
  have h₀ := even_row he hp.pos (by have := hp.eq_two_or_odd.resolve_left hp₂;omega)
    (d:=q-1) (by omega) (by have := hq.eq_two_or_odd;omega)
    ((Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans_lt hl)
  have h₁ := Nat.mul_le_mul_right (a p*a (q-1)) (double_at_prime hp hp₂)
  have h₂ := Nat.le_of_mul_le_mul_left (h₁.trans h₀) (by decide : 0<3)
  have h₃ := h₂.trans_lt (increasing (Nat.mul_lt_mul_of_pos_left
    (show q-1<q by omega) hp.pos))
  rw [mult_eq p q]
  apply Nat.mul_le_mul_right
  by_contra! h
  have h₄ := Nat.mul_le_mul_right (a q) (show mult p q+1 ≤ a p by omega)
  rw [Nat.succ_mul,←mult_eq] at h₄
  have h₅ := increasing.monotone hle
  have h₆ : a p*a q=a p*a (q-1)+a p := by
    rw [OMA.A211384.prime_increment q ho hq,Nat.mul_succ]
  omega

theorem prime_product (he : ¬Decrease N) (hp : p.Prime) (hq : q.Prime)
    (ho : ¬2∣p ∨ ¬2∣q) (hl : p*q<N) :
    a p*a q ≤ a (p*q) := by
  have := hp.two_le
  have := hq.two_le
  by_cases h : p≤q
  · exact prime_order he hp hq (by omega) h hl
  rw [mul_comm (a p),mul_comm p q]
  exact prime_order he hq hp (by omega) (by omega) (by rwa [mul_comm])

theorem product_odd (he : ¬Decrease N) (hx : 1<x) (hy : 1<y) (ho : ¬2∣x)
    (hl : x*y<N) : a x*a y ≤ a (x*y) := by
  obtain ⟨p,hp,⟨u,hu⟩⟩ := Nat.exists_prime_and_dvd (by omega : x≠1)
  obtain ⟨q,hq,⟨v,hv⟩⟩ := Nat.exists_prime_and_dvd (by omega : y≠1)
  have hp₀ : ¬2∣p := fun h => ho (hu.symm ▸ dvd_mul_of_dvd_left h _)
  have hu₀ : ¬2∣u := fun h => ho (hu.symm ▸ dvd_mul_of_dvd_right h _)
  have hu' := Nat.pos_of_mul_pos_left (show 0<p*u by omega)
  have hv' := Nat.pos_of_mul_pos_left (show 0<q*v by omega)
  have hxq := (Nat.mul_le_mul_left x (Nat.le_of_dvd (show 0<y by omega) ⟨v,hv⟩)).trans_lt hl
  have h₀ := prime_product he hp hq (.inl hp₀)
    ((Nat.mul_le_mul_right q (Nat.le_of_dvd (show 0<x by omega) ⟨u,hu⟩)).trans_lt hxq)
  have h₁ : a x*a q ≤ a (x*q) := by
    have h := super he hq.pos hu' hp.one_lt (.inr hu₀) (by rw [show q*u*p=x*q by rw [hu];ring]; exact hxq)
    rw [mul_comm q p,mul_comm u p,←hu,show q*u*p=x*q by rw [hu];ring] at h
    apply Nat.le_of_mul_le_mul_right _ (pos _ hp.pos)
    rw [show a x*a q*a p=a p*a q*a x by ring]
    exact (Nat.mul_le_mul_right _ h₀).trans h
  have h₂ := super he (by omega : 0<x) hv' hq.one_lt (.inl ho)
    (by rw [hv] at hl; convert hl using 1; ring)
  rw [mul_comm v q,←hv,show x*v*q=x*y by rw [hv];ring] at h₂
  apply Nat.le_of_mul_le_mul_right _ (pos _ hq.pos)
  rw [show a x*a y*a q=a x*a q*a y by ring]
  exact (Nat.mul_le_mul_right _ h₁).trans h₂

theorem product (he : ¬Decrease N) (hx : 1<x) (hy : 1<y)
    (ho : ¬2∣x ∨ ¬2∣y) (hl : x*y<N) :
    a x*a y ≤ a (x*y) := by
  rcases ho with ho|ho
  · exact product_odd he hx hy ho hl
  rw [mul_comm (a x),mul_comm x]
  exact product_odd he hy hx ho (by rwa [mul_comm])

end A211384GrowthTriple
#print axioms A211384GrowthTriple.double_at_prime
#print axioms A211384GrowthTriple.even_row
#print axioms A211384GrowthTriple.prime_order
#print axioms A211384GrowthTriple.prime_product
#print axioms A211384GrowthTriple.product_odd
#print axioms A211384GrowthTriple.product
