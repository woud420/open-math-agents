import A211384Track22FiniteOrbitRecord

/-!
# Selecting a single index with both a large modulus and many primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_record_split (hx : w<x) (hw : 1<w) (hl : x≤3*w)
    (hc : x.primeFactors.card≤k) : modulus x≤a ((x+1)/2)*a w^k := by
  have hx' : 0<x := by omega
  have hh : modulus x∣a ((x+1)/2)*∏ r∈x.primeFactors.erase 2, a (x/r) := by
    by_contra! hm
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hm
    have hp := hr.large
    have hi : x/r=i := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
    by_cases h₂ : r=2
    · subst r
      exact hv (Nat.dvd_mul_right_of_dvd (by rw [show (x+1)/2=i by omega]) _)
    have hm : r∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨i,he⟩,by omega⟩
    rw [←hi] at hv
    exact hv (Nat.dvd_mul_left_of_dvd (Finset.dvd_prod_of_mem (fun r=>a (x/r))
      (Finset.mem_erase.mpr ⟨h₂,hm⟩)) _)
  have ht : ∀ r∈x.primeFactors.erase 2, 0<x/r ∧ x/r≤w := by
    intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hr,hv,_⟩ := Nat.mem_primeFactors.mp hr
    have hg := Nat.mul_div_cancel' hv
    have := hr.two_le
    have := Nat.mul_le_mul_right (x/r) (by omega : 3≤r)
    exact ⟨Nat.pos_of_mul_pos_left (by omega : 0<r*(x/r)),by omega⟩
  have hw' := positive (by omega : 0<w)
  apply Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (positive (by omega))
    (Finset.prod_pos fun r hr=>positive (ht r hr).1)) hh)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun r hr=>term_mono (ht r hr).2)))
  rw [Finset.prod_const]
  apply Nat.mul_le_mul_left
  have hu := le_trans (show (x.primeFactors.erase 2).card≤x.primeFactors.card from Finset.card_erase_le) hc
  exact Nat.pow_le_pow_right hw' (by omega)



def OrbitRecord (w k : Nat) :=
  ∃ d, w<d ∧ d≤3*w ∧ k<d.primeFactors.card ∧
    a w^(k+2)<modulus d ∧ a d≤d*modulus d

theorem orbit_record_select (hw : 26≤w)
    (ht : ∃ d,w<d ∧ d≤3*w ∧ a w^(2*k+6)<modulus d ∧ a d≤d*modulus d) :
    OrbitRecord w k := by
  obtain ⟨d,hd,hy,hm,hb⟩ := ht
  have h₀ := above (by omega : 1<w)
  have ha := Nat.le_self_pow (by omega : k+2≠0) (a w)
  have hh := positive (by omega : 0<w)
  by_cases he : k<d.primeFactors.card
  · exact ⟨d,hd,hy,he,lt_of_le_of_lt (Nat.pow_le_pow_right hh (by omega)) hm,hb⟩
  have h₁ := lt_of_lt_of_le hm (orbit_record_split hd (by omega) hy (by omega : d.primeFactors.card≤k))
  have h₂ : a w^(k+6)<a ((d+1)/2) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a w^k)
    rwa [←Nat.pow_add,show k+6+k=2*k+6 by omega]
  have h₃ : w<(d+1)/2 := by
    by_contra! hf
    exact not_lt_of_ge (le_trans (term_mono hf) (Nat.le_self_pow (by omega) _)) h₂
  have h₄ : a w+((d+1)/2-w)*a w^(k+2)<a ((d+1)/2) := by
    have h₅ := Nat.mul_le_mul_right (a w^(k+2)) (by omega : (d+1)/2-w+1≤a w)
    rw [Nat.succ_mul,←Nat.pow_succ'] at h₅
    change _≤a w^((k+2)+1) at h₅
    exact lt_of_le_of_lt (le_trans (by omega : _≤a w^((k+2)+1))
      (Nat.pow_le_pow_right hh (by omega))) h₂
  obtain ⟨i,hi,h₅,h₆,h₇⟩ := orbit_record_fee (by omega : 2≤w) h₃.le ha h₄
  refine ⟨i,hi,by omega,?_,h₆,h₇⟩
  by_contra! hj
  exact not_lt_of_ge (le_trans (orbit_half_floor (by omega : 0< i) (by omega : i≤2*w))
    (Nat.pow_le_pow_right hh (by omega))) h₆

end A211384Rounding
#print axioms A211384Rounding.orbit_record_split
#print axioms A211384Rounding.orbit_record_select
