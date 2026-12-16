import A211384EvenTripleCarry

/-!
# A low predecessor must occur before twice the larger prime

The last argument applies to every odd prime p with Q₂(p) dividing 36,
in particular to each odd prime through 37. At a drop at 2pq,
the relevant threshold at 2q is three, not two.
-/
namespace A211384EvenTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong A211384Short
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {p q m k h i b T R j z : ℕ}


open A211384Edge A211384GreedyTable.Fifth
variable {t n N : ℕ}

theorem six_carry (hp : p.Prime) (hp' : 3≤p)
    (hq : q.Prime) (hq' : 3≤q) (h₁ : mult 2 p ∣ 36) (h₂ : mult 2 q ∣ 36)
    (hh : 27∣a (4*q)) (hv : mult 2 (2*(p*q))=2) (hw : 2 < mult 2 (2*(p*q)-1)) :
    Earlier (2*(2*(p*q))) :=
  carry_descent (b:=4) (k:=2) hp hq Nat.prime_three (by decide)
    (three_not_prime_term hp hp') (three_not_prime_term hq hq')
    (by decide) le_rfl h₁ h₂ hh hv hw

theorem before_twice (hp : p.Prime) (hp' : 3≤p) (hq : q.Prime)
    (h₁ : mult 2 p ∣ 12) (hv : mult 2 (2*(p*q))=2) (hw : 2 < mult 2 (2*(p*q)-1))
    (he : ¬Earlier (2*(2*(p*q)))) (ht : mult 2 (2*q)≤3) (hq' : 155≤2*q) :
    mult 2 (2*q-1)≤3 := by
  have hd := Nat.mul_le_mul hp.two_le hq.two_le
  have hx := Nat.mul_le_mul_right q hp.two_le
  have hy : ¬Earlier (4*q) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  by_contra! hz
  have hq₀ := low_three hq' ht
  have hh := (three_jump hq' ht hz).2.1
  have ha := twice_modulus hq
  have hb := prime_multiple hq (by omega)
  have hc := Nat.mul_le_mul_right (a q) (four_eighteen (by omega : 200≤q) le_rfl hy)
  have hr := mult_eq 2 q
  have hr' := mult_lower hq.pos 2
  have hr'' := pos _ hq.pos
  rw [←mult_eq,show 4*q=2*(2*q) by omega,mult_eq 2 (2*q)] at hc
  have ht' : mult 2 (2*q)=3 := by
    by_contra! h
    have h' := mult_lower (show 0<2*q by omega) 2
    have he' := binary_descent hq (by decide : 0≤3) (by simp;omega)
      (by simp;omega) (by simp;omega)
    exact hy (by simpa using he')
  rw [ht'] at hc
  have h₂ : mult 2 q=6 ∨ mult 2 q=9 := by
    have ha₁ := Nat.le_of_mul_le_mul_right (show 6*a q ≤ mult 2 q*a q by omega) hr''
    have ha₂ := Nat.le_of_mul_le_mul_right (show mult 2 q*a q ≤ 9*a q by omega) hr''
    omega
  rcases h₂ with h₂|h₂
  · apply he
    apply carry_descent (b:=4) (k:=1) hp hq Nat.prime_three (by decide)
      (three_not_prime_term hp hp') (three_not_prime_term hq (by omega))
      (by decide) le_rfl h₁ (by rw [h₂];decide) _ hv hw
    rw [show 4*q=2*(2*q) by omega,mult_eq 2 (2*q),ht',hr,h₂]
    omega
  apply he
  apply six_carry hp hp' hq (by omega) (h₁.trans (by decide)) (by rw [h₂];decide) _ hv hw
  rw [show 4*q=2*(2*q) by omega,mult_eq 2 (2*q),ht',hr,h₂]
  omega

theorem before_first (hp : p.Prime) (hp' : 3≤p) (hq : q.Prime)
    (h₁ : mult 2 p ∣ 36) (hv : mult 2 (2*(p*q))=2) (hw : 2 < mult 2 (2*(p*q)-1))
    (he : ¬Earlier (2*(2*(p*q)))) : ¬FirstLow (2*q) := by
  intro ht
  have hx := Nat.mul_le_mul_right q hp.two_le
  have hy : ¬Earlier (4*q) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  obtain ⟨hh,_,hq₀,ha,_⟩ := ht.twice hq hy
  exact he (six_carry hp hp' hq (by omega) h₁ (by rw [hq₀];decide)
    (by rw [ha];exact dvd_mul_right ..) hv hw)

theorem through37 (hp : p.Prime) (hp' : 3≤p) (hu : p≤37) (hq : q.Prime)
    (hv : mult 2 (2*(p*q))=2) (hw : 2 < mult 2 (2*(p*q)-1))
    (he : ¬Earlier (2*(2*(p*q)))) :
    4 ≤ mult 2 (2*q) ∨ ∃ t, t < 2*q ∧ FirstLow t := by
  have h₁ : mult 2 p ∣ 36 := by
    unfold mult
    rw [←table_eq p (by omega) (by omega),←table_eq (2*p) (by omega) (by omega)]
    exact (by decide +kernel : ∀ i : Fin 38, 3≤ i.val → i.val.Prime →
      table5 (2*i.val)/table5 i.val ∣ 36) ⟨p,by omega⟩ hp' hp
  have hd := Nat.mul_le_mul hp.two_le hq.two_le
  have hz := low_double (by omega) hv
  have hh := Nat.mul_le_mul_right q hu
  by_cases hb : 4 ≤ mult 2 (2*q)
  · exact .inl hb
  obtain ⟨t,ht,ht'⟩ := first_below (by omega : 155≤2*q) (by omega)
  exact .inr ⟨t,lt_of_le_of_ne ht (fun h => before_first hp hp' hq h₁ hv hw he
    (by rwa [←h])),ht'⟩

end A211384EvenTriple
#print axioms A211384EvenTriple.before_twice
#print axioms A211384EvenTriple.before_first
#print axioms A211384EvenTriple.through37
