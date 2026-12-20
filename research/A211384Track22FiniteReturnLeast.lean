import A211384Track22FiniteReturnList
import A211384Track22OriginRungTop

/-!
# The quotient at the least prime of the base needs many distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.return_component (ht : TieLeast r (r*x)) (h : Prior n)
    (hx : 0<x) (hn : r*x≤n) (hs : SmallFour (r*x))
    (ha : a (r*x)=modulus (r*x)) (hd : s∣Q r x)
    (hh : s.primeFactors.card≤2*k+3) (hk : 0<k) :
    s*a x*a (Nat.sqrt (r*x))≤a (r*x-1)^(k+2) := by
  obtain ⟨l,ho,he,hl,hv⟩ := return_list ht.1 hx ha hd
  have hi := ht.1.large
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (fee_pos (by omega) hx he) hv)))
  by_cases hb : r=2
  · subst r
    exact ht.even_fee h hx hn hs ho he (by omega) hk
  exact ht.odd_fee h (by omega) hx hn hs ho he (by omega) hk

theorem TieLeast.return_two (ht : TieLeast r (r*x)) (h : Prior n)
    (hx : 0<x) (hn : r*x≤n) (hs : SmallFour (r*x))
    (ha : a (r*x)=modulus (r*x)) (hd : s∣Q r x)
    (hh : s.primeFactors.card≤2) : s*a 2≤a (r*x-1) := by
  obtain ⟨l,ho,he,hl,hv⟩ := return_list ht.1 hx ha hd
  have hi := ht.1.large
  have hh : 2<r*x := by
    obtain ⟨_,_,_,t,hu,_,_,hv,_,_,_⟩ := hs
    have := hu.prime.large
    have := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<r) hx) hv.dvd
    omega
  have hl' := h.least_delete_pairs ht hx hn hs ho he
    (fun i hi'=>le_trans hi (ht.large hs hx (he i hi')) : ∀ i∈l,2≤ i)
    hh (k:=1) (by omega)
  rw [Nat.pow_one,Nat.pow_one] at hl'
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (fee_pos (by omega) hx he) hv)) hl'

theorem Peak.return_least (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (he : z=r*x) (ht : TieLeast r z)
    (hb : 0<b) (hd : Q r x∣b*s) (hv : s∣Q r x)
    (hu : a (z-1)^(k+2)<c*a z) (hc : c*b≤a (Nat.sqrt z)) (hk : 0<k) :
    2*k+3<s.primeFactors.card := by
  subst z
  by_contra! hl
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hi := ht.return_component h.before hx hn (h.high_slot (by omega) hs hf hh).2.1 ha hv hl hk
  rw [←quot r x] at hu
  have hs' := Nat.pos_of_dvd_of_pos hv (q_pos (Nat.zero_lt_of_lt ht.1.large) hx)
  apply Nat.not_le_of_gt (Nat.lt_of_le_of_lt hi hu)
  apply le_trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (Nat.mul_pos hb hs') hd)))
  rw [←Nat.mul_assoc c,←Nat.mul_assoc c,Nat.mul_comm (c*b) s,Nat.mul_right_comm]
  exact Nat.mul_le_mul_left _ hc

end A211384Rounding
#print axioms A211384Rounding.TieLeast.return_component
#print axioms A211384Rounding.TieLeast.return_two
#print axioms A211384Rounding.Peak.return_least
