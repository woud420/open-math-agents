import A211384Dual18Groups
import A211384Dual18Previous

/-!
# The alternatives at the first divisor of quotient four

When no pair grows sevenfold, choose the smallest divisor attaining
the top exponent of five. Above it in the divisor lattice, the doubling
quotient cannot be five. Either at that divisor and its immediate
predecessor the quotient is four, or a prime multiplication decreases
the doubling quotient from at least six to four strictly below d.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


variable {u w : ℕ}

theorem Anchor.avoid (h : Anchor d t u) (hv : mult 2 d=2) (ht : t.Prime) (ht' : t≠2)
    (huz : u∣x) (hxd : x∣d) : ¬t∣mult 2 x := by
  have hd := h.positive.trans h.proper
  have hx := Nat.pos_of_dvd_of_pos hxd hd
  have h₀ := h.top
  have h₁ := val_le h.positive hx huz t
  have h₂ := val_le (Nat.mul_pos (by decide : 0<2) hx) (Nat.mul_pos (by decide) hd)
    (Nat.mul_dvd_mul_left 2 hxd) t
  have h₃ : 0 < mult 2 x := lt_of_lt_of_le (by decide : 0<2) (mult_lower hx 2)
  have h₄ : ¬t∣2 := fun he => ht' ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp he)
  rw [val,val,mult_eq,mult_eq 2 d,hv,Nat.factorization_mul h₃.ne' (pos _ hx).ne',
    Nat.factorization_mul (by decide : 2≠0) (pos _ hd).ne',Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h₄] at h₂
  intro hdiv
  have h₅ := (ht.pow_dvd_iff_le_factorization (k:=1) h₃.ne').mp (by simpa)
  unfold val at h₀ h₁
  omega

structure Run (d u : ℕ) : Prop where
  divides : u ∣ d
  proper : u<d
  big : 2500000<u
  composite : ¬u.Prime
  five : 5∣weight u
  before : mult 2 (u-1)=4
  current : mult 2 u=4

structure Fall (d u p z : ℕ) : Prop where
  prime : p∈d.primeFactors
  base : u∣z
  upper : p*z ∣ d
  proper : p*z<d
  big : 2500000<p*z
  shares : mult 2 (d/p)=4
  high : 6≤ mult 2 z
  low : mult 2 (p*z)=4

theorem Group.four (h : Group d 5 u 4)
    (hf : A211384Jump17.Failure 2 8 4 d) (hv : mult 2 d=2) (ho : ¬2∣d)
    (hu : 9≤u) : Run d u ∨ ∃ p z, Fall d u p z := by
  obtain ⟨q,hq,hq'⟩ := h.deletion
  have hd := h.positive.trans h.proper
  have hex : ∃ i, u∣i ∧ i∣d ∧ 0< i ∧ i<d ∧ mult 2 i=4 :=
    ⟨d/q,hq',Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq),row_pos hq,
      Nat.div_lt_self hd (Nat.prime_of_mem_primeFactors hq).one_lt,h.rows _ hq hq'⟩
  let i := Nat.find hex
  obtain ⟨hi,hid,hi₀,hi',hi₄⟩ : u∣i ∧ i∣d ∧ 0< i ∧ i<d ∧ mult 2 i=4 := Nat.find_spec hex
  have hui := Nat.le_of_dvd hi₀ hi
  have hio : ¬2∣i := fun h' => ho (h'.trans hid)
  have hi₁ := four_option (by omega) hi₄
  have hl : 2500000< i ∧ ¬i.Prime := (hi₁.resolve_left (by omega)).resolve_left (by omega)
  by_cases he : u=i
  · rw [←he] at hi₄ hl
    have h₀ := h.primitive (by omega) (by decide)
    have h₁ := prior_cap (by omega) h₀ (by decide) hi₄ (n:=5) (by decide)
    have h₂ := hf.prior (u-1) (by omega) (by omega)
    exact .inl ⟨h.divides,h.proper,hl.1,hl.2,h₀,by omega,hi₄⟩
  right
  obtain ⟨b,hb⟩ := hi
  obtain ⟨p,hp,c,hc⟩ := Nat.exists_prime_and_dvd (n:=b)
    (by intro hh;rw [hh,mul_one] at hb;exact he hb.symm)
  let z := u*c
  have heq : p*z=i := by unfold z;rw [hb,hc,mul_left_comm]
  have hz : 0<z := Nat.pos_of_mul_pos_left (heq.symm ▸ hi₀ : 0<p*z)
  have hz₀ : u∣z := dvd_mul_right ..
  have hz₁ : z∣i := by rw [←heq];exact dvd_mul_left ..
  have hz₂ := hz₁.trans hid
  have hzi : z< i := by rw [←heq];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hz
  have hz₃ := hf.prior z (by have := Nat.le_of_dvd hz hz₀;omega) (hzi.trans hi')
  have hz₄ : mult 2 z≠4 := fun h' =>
    Nat.find_min hex hzi ⟨hz₀,hz₂,hz,hzi.trans hi',h'⟩
  have hz₅ := h.toAnchor.avoid hv (by decide) (by decide) hz₀ hz₂
  have hp₁ : p*z∣d := by rw [heq];exact hid
  have hp₂ := (dvd_mul_right p z).trans hp₁
  have hp₃ : p∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hp₂,hd.ne'⟩
  have hp₄ : z∣d/p := (Nat.dvd_div_iff_mul_dvd hp₂).mpr (by
    exact hp₁)
  exact ⟨p,z,hp₃,hz₀,hp₁,by omega,by omega,h.rows p hp₃ (hz₀.trans hp₄),
    by omega,by rw [heq];exact hi₄⟩

theorem Group.five (h : Group d 3 u 5)
    (hf : A211384Jump17.Failure 2 8 4 d) (hv : mult 2 d=2) (hu : 9≤u) :
    (3∣weight u ∧ (mult 2 u=4 ∨ mult 2 u=5) ∧ mult 2 (u-1)≤7) ∨
    ∃ p z, p∈d.primeFactors ∧ u∣z ∧ p*z∣d ∧ p*z<d ∧ mult 2 (d/p)=5 ∧
      7≤ mult 2 z ∧ (mult 2 (p*z)=4 ∨ mult 2 (p*z)=5) := by
  obtain ⟨q,hq,hq'⟩ := h.deletion
  have hd := h.positive.trans h.proper
  have hex : ∃ i, u∣i ∧ i∣d ∧ 0< i ∧ i<d ∧ mult 2 i≤5 :=
    ⟨d/q,hq',Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq),row_pos hq,
      Nat.div_lt_self hd (Nat.prime_of_mem_primeFactors hq).one_lt,(h.rows _ hq hq').le⟩
  let i := Nat.find hex
  obtain ⟨hi,hid,hi₀,hi',hi₄⟩ : u∣i ∧ i∣d ∧ 0< i ∧ i<d ∧ mult 2 i≤5 := Nat.find_spec hex
  have hui := Nat.le_of_dvd hi₀ hi
  have hl := hf.prior i (by omega) hi'
  by_cases he : u=i
  · rw [←he] at hi₄ hl
    have h₀ := h.primitive (by omega) (by decide)
    refine .inl ⟨h₀,by omega,?_⟩
    exact Nat.le_of_lt_succ (prior_cap (by omega) h₀ (by decide) (n:=8)
      (show mult 2 u=mult 2 u by rfl) (by omega))
  right
  obtain ⟨b,hb⟩ := hi
  obtain ⟨p,hp,c,hc⟩ := Nat.exists_prime_and_dvd (n:=b)
    (by intro hh;rw [hh,mul_one] at hb;exact he hb.symm)
  let z := u*c
  have heq : p*z=i := by unfold z;rw [hb,hc,mul_left_comm]
  have hz : 0<z := Nat.pos_of_mul_pos_left (heq.symm ▸ hi₀ : 0<p*z)
  have hz₀ : u∣z := dvd_mul_right ..
  have hz₁ : z∣i := by rw [←heq];exact dvd_mul_left ..
  have hz₂ := hz₁.trans hid
  have hzi : z< i := by rw [←heq];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hz
  have hz₄ : ¬mult 2 z≤5 := fun h' =>
    Nat.find_min hex hzi ⟨hz₀,hz₂,hz,hzi.trans hi',h'⟩
  have hz₅ := h.toAnchor.avoid hv (by decide) (by decide) hz₀ hz₂
  have hp₁ : p*z∣d := by rw [heq];exact hid
  have hp₂ := (dvd_mul_right p z).trans hp₁
  have hp₃ : p∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hp₂,hd.ne'⟩
  have hp₄ : z∣d/p := (Nat.dvd_div_iff_mul_dvd hp₂).mpr hp₁
  exact ⟨p,z,hp₃,hz₀,hp₁,by omega,h.rows p hp₃ (hz₀.trans hp₄),
    by omega,by rw [heq];omega⟩

end A211384Dual18
#print axioms A211384Dual18.Group.four
#print axioms A211384Dual18.Group.five
