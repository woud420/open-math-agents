import A211384Track22FiniteFourthCost

/-!
# All but two deletions save a square-root term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.payment_large (ht : TieLeast r (r*x)) (hx : 0<x)
    (hs : SmallFour (r*x)) (hw : 0<w)
    (hi : i∈(r*x).primeFactors.erase r) (hj : j∈(r*x).primeFactors.erase r)
    (hij : i<j) : a (Nat.sqrt (r*x))≤rootPayment r w x i := by
  have he : ∀ s∈(r*x).primeFactors.erase r, Removed r x (x/s) ∧ x=s*(x/s) := by
    intro s hf
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hf
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hv := (prime_iff.mpr hp).coprime_of_not_dvd (fun h=>hn
      ((ht.1.factors s h).resolve_left (Nat.ne_of_gt hp.one_lt)))
    have hh := (Nat.mul_div_cancel' (hv.dvd_of_dvd_mul_left hd)).symm
    exact ⟨⟨s,prime_iff.mpr hp,hn,hh⟩,hh⟩
  obtain ⟨hu,hu'⟩ := he _ hi
  obtain ⟨hv,hv'⟩ := he _ hj
  have hl : x/j<x/i := by
    have hd := Nat.mul_lt_mul_of_pos_right hij (Nat.pos_of_dvd_of_pos hv.dvd hx)
    exact Nat.lt_of_mul_lt_mul_left (a:=i) (by omega)
  rw [rootPayment,if_neg (Finset.mem_erase.mp hi).1]
  exact term_mono (le_trans (ht.root hs hx hv hu hl) (Nat.le_mul_of_pos_left _ hw))

theorem TieLeast.payment (ht : TieLeast r (r*x)) (hx : 0<x)
    (hs : SmallFour (r*x)) (hw : 0<w) :
    a (Nat.sqrt (r*x))^((r*x).primeFactors.card-2)≤
      ∏ s∈(r*x).primeFactors,rootPayment r w x s := by
  have hr := ht.1.large
  have ha : r∈(r*x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp ht.1,Nat.dvd_mul_right ..,(Nat.mul_pos (by omega) hx).ne'⟩
  rw [←Finset.mul_prod_erase _ _ ha,show rootPayment r w x r=1 by simp [rootPayment],Nat.one_mul]
  let e := (r*x).primeFactors.erase r
  by_cases he : e.Nonempty
  · let j := e.max' he
    have hj : j∈e := e.max'_mem he
    have hd := Finset.mem_erase.mp hj
    have hp : 0<rootPayment r w x j := by
      obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp hd.2
      have hf := (prime_iff.mpr hp).coprime_of_not_dvd
        (fun h=>hd.1 ((ht.1.factors j h).resolve_left (Nat.ne_of_gt hp.one_lt)))
      rw [rootPayment,if_neg hd.1]
      exact positive (Nat.mul_pos hw (Nat.div_pos (Nat.le_of_dvd hx
        (hf.dvd_of_dvd_mul_left hv)) hp.pos))
    have hc : (e.erase j).card=(r*x).primeFactors.card-2 := by
      rw [Finset.card_erase_of_mem hj,show e.card=_ from Finset.card_erase_of_mem ha]
      omega
    rw [←Finset.mul_prod_erase _ _ hj,←hc,←Finset.prod_const]
    apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
    apply Finset.prod_le_prod'
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    exact ht.payment_large hx hs hw hi hj (lt_of_le_of_ne (e.le_max' _ hi) hne)
  have hc := Finset.card_erase_of_mem ha
  have he' : (r*x).primeFactors.erase r=∅ := Finset.not_nonempty_iff_eq_empty.mp he
  rw [he',Finset.card_empty] at hc
  simp [he',show (r*x).primeFactors.card-2=0 by omega]

end A211384Rounding
#print axioms A211384Rounding.TieLeast.payment_large
#print axioms A211384Rounding.TieLeast.payment
