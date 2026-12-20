import A211384Track22FiniteTieMassInterval

/-!
# Tightening the eventual estimate at all large deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieMassCap (b w : Nat) :=
  ∀ i, 0< i → w≤ i → (b*tieBits i)^2≤100^2*i^3

def tieMassLarge (x w : Nat) :=
  ∑ r∈x.primeFactors with w≤x/r, tieBits (x/r)

theorem TieMassCap.large (h : TieMassCap b w) (hb : 100≤b) (x : Nat) :
    ((b+1)*tieMassLarge x w)^2≤99^2*x^3 := by
  let s := x.primeFactors.filter (fun r=>w≤x/r)
  have ht := tie_mass_contraction (y:=100^2*x^3) (s:=s) (f:=fun r=>b*tieBits (x/r))
    (fun _ hr=>(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1) (by
      intro r hr
      obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hr
      apply Nat.le_trans (Nat.mul_le_mul_right _ (h _ (tie_mass_div hr).1 hh))
      rw [Nat.mul_assoc,←Nat.mul_pow,Nat.div_mul_cancel (Nat.mem_primeFactors.mp hr).2.1])
  rw [←Finset.mul_sum] at ht
  change (10000*(b*tieMassLarge x w))^2≤_ at ht
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(10000*100)^2)
  rw [←Nat.mul_pow]
  have hv : 10000*100*((b+1)*tieMassLarge x w)≤101*(10000*(b*tieMassLarge x w)) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc 10000,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_trans (Nat.pow_le_pow_left hv 2)
  rw [Nat.mul_pow]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (by omega)

theorem tie_mass_log (hx : 0<x) : x.log2≤x :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le hx.ne'))

theorem tie_mass_small_sum (hx : 0<x) (w : Nat) :
    tieSum x ≤ tieMassLarge x w+x*w^2 := by
  rw [tieSum,←Finset.sum_filter_add_sum_filter_not _ (fun r=>w≤x/r)]
  apply Nat.add_le_add_left
  let s := x.primeFactors.filter (fun r=>¬w≤x/r)
  have hc : s.card≤x := Nat.le_trans (Finset.card_le_card (Finset.filter_subset _ _))
    (Nat.le_trans (tie_supply_card hx) (tie_mass_log hx))
  have hh : ∀ r∈s, tieBits (x/r)≤w^2 := by
    intro r hr
    obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hr
    have hv := tie_mass_universal (tie_mass_div hr).1
    have hd := Nat.le_trans (Nat.pow_le_pow_left (Nat.lt_of_not_ge ht).le 3)
      (Nat.pow_le_pow_right (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge ht)) (by decide : 3≤2*2))
    rw [Nat.pow_mul] at hd
    exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge (Nat.le_trans hv hd)
      (Nat.pow_lt_pow_left hg (by decide)))
  have hm := Finset.sum_le_sum hh
  rw [Finset.sum_const,smul_eq_mul] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_right _ hc)

end A211384Rounding
#print axioms A211384Rounding.TieMassCap.large
#print axioms A211384Rounding.tie_mass_log
#print axioms A211384Rounding.tie_mass_small_sum
