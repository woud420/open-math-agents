import A211384CompositeCrossOrder

/-!
# At most three crossing pairs for the large Pell option

Write C=a(p(q−1)), D=a((p−1)q). In the large Pell option
we have C=c X Y(F+4), D=d X Y F with 1≤d<c≤3. The product
a((p−1)(q−1)) lies strictly below D and is a multiple of Y(F+4).
Its multiplier is therefore strictly below d X.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

variable {p q m X Y F : ℕ}

theorem crossing_pair :
    ∀ᶠ q : ℕ in atTop, ∀ Q p m X Y F : ℕ, 0<Q → Q^1601 ≤ q →
      p.Prime → 11≤p → 2 ≤ m → q.Prime → q≤Q*p → q-1=m*(p-1) →
      a p=X → a (p-1)=Y → F=4*Y+1 → a q=X*F → a (p*q)=X*F^2 →
      ∃ c d e : ℕ, 0<d ∧ d<c ∧ c≤3 ∧ 0<e ∧ e<d*X ∧
        a (p*(q-1))=X*(Y*(F+4))*c ∧ a ((p-1)*q)=Y*(X*F)*d ∧
        a ((p-1)*(q-1))=Y*(F+4)*e := by
  filter_upwards [strict_crossing] with q hw Q p m X Y F
    hQ hQ' hp hp₃ hm hq hqp he hX hY hF hZ hA
  have h₀ := Nat.mul_le_mul_right (p-1) hm
  have hq₃ : 3*p≤2*q := by omega
  have hq' : 3≤q := by omega
  have hy : 10≤Y := by
    rw [←hY]
    exact (show 10≤p-1 by omega).trans (increasing.id_le _)
  have hx : X=Y+1 := by rw [←hX,←hY,OMA.A211384.prime_increment p (by omega) hp]
  have hz : a (q-1)=Y*(F+4) := by
    have h₁ := OMA.A211384.prime_increment q hq' hq
    have h₂ : X*F=Y*(F+4)+1 := by rw [hx,hF];ring
    omega
  have hcop := disjoint_terms (OMA.A211384.prime_increment q hq' hq)
    (dvd_refl q) (show p-1∣q-1 by rw [he];exact dvd_mul_left ..)
  obtain ⟨d,hd⟩ := hcop.symm.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right (p-1) q)) (term_dvd (dvd_mul_left q (p-1)))
  have hd' : 0<d := Nat.pos_of_mul_pos_left (show 0<a (p-1)*a q*d by
    rw [←hd];exact pos _ (Nat.mul_pos (by omega) hq.pos))
  obtain ⟨c,_,_,hc,_,hC,_,_,_⟩ := crossing_pell hx hy hF he hm (by omega) hX hq hZ hA
  rw [←mul_assoc X] at hC
  have h₁ : a (p*q) ≤ (q*a q)^2 := by
    rw [hA,hZ,mul_pow,mul_pow]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (pow_pos hq.pos 2))
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have hd₁ := hw Q p c d hQ hQ' hp (by omega) hq₃ hq hqp h₁ (by omega)
    (by rwa [hX,hz]) hd
  rw [hY,hZ] at hd
  obtain ⟨e,hE⟩ := term_dvd (dvd_mul_left (q-1) (p-1))
  have he' : 0<e := Nat.pos_of_mul_pos_left (show 0<a (q-1)*e by
    rw [←hE];exact pos _ (Nat.mul_pos (by omega) (by omega)))
  rw [hz] at hE
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left (show q-1<q by omega)
    (by omega : 0<p-1))
  rw [hd,hE] at h₂
  have h₃ : e<d*X := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Y*(F+4))
    refine h₂.trans_le ?_
    have h₄ := Nat.mul_le_mul_left (Y*X*d) (show F≤F+4 by omega)
    nlinarith only [h₄]
  exact ⟨c,d,e,hd',hd₁,hc,he',h₃,hC,hd,hE⟩

end A211384Composite

#print axioms A211384Composite.crossing_pair
