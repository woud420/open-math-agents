import A211384Track22FiniteGreedyOriginRetainPrice

/-!
# Paying deep descendants once for each prime of the local index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCurrent (p k : Nat) := (2*p+1)^(k+1)

def originSideCut (p i k r : Nat) :=
  if r^originDigit r k∣i then Q p (p*(i/r^originDigit r k)) else 1

def originSidePurse (p i k : Nat) := ∏ r∈i.primeFactors,originSideCut p i k r

theorem origin_side_purse_pos (hp : 0<p) (hi : 0< i) (k : Nat) : 0<originSidePurse p i k := by
  apply Finset.prod_pos
  intro r hr
  have hv := (Nat.mem_primeFactors.mp hr).1.pos
  unfold originSideCut
  split
  · rename_i hh
    exact q_pos hp (Nat.mul_pos hp (Nat.div_pos (Nat.le_of_dvd hi hh) (Nat.pow_pos hv)))
  decide

theorem origin_side_purse_covers (hi : 0< i) (hj : CornerIndex i j)
    (he : j∉originLayer i k) (p : Nat) :
    a (p*p*j)∣originSidePurse p i k*a (p*i) := by
  obtain ⟨r,hr,hh⟩ := origin_layer_missing hi hj he
  have hv := Nat.dvd_trans hh hj.complement.2.1
  have hu := (Nat.dvd_div_iff_mul_dvd hv).mpr
    (Nat.dvd_trans (Nat.mul_dvd_mul_right hh j) (dvd_of_eq hj.complement.2.2))
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left (p*p) hu))
  rw [Nat.mul_assoc,←quot]
  apply Nat.mul_dvd_mul _ (divides (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hv)))
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (originSideCut p i k) hr)
  rw [originSideCut,if_pos hv]

theorem Prior.origin_side_purse (h : Prior n) (hp : IsPrime p) (hz : 1<z)
    (hn : z≤n) (hi : CornerIndex z i) (ho : z.primeFactors.card≤s) (k : Nat) :
    originSidePurse p i (originCurrent p (s*k))^k≤a (z-1) := by
  have hp' := hp.large
  have hv := Nat.le_trans (Finset.card_le_card
    (Nat.primeFactors_mono hi.2.2 (by omega : z≠0))) ho
  have hy := positive (by omega : 0<z-1)
  rcases i.primeFactors.eq_empty_or_nonempty with he|he
  · rw [originSidePurse,he,Finset.prod_empty,Nat.one_pow]
    exact hy
  let K := originCurrent p (s*k)
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image _ (originSideCut p i K) he
  have hh := Finset.prod_le_prod' hm
  rw [Finset.prod_const] at hh
  have hu : 0<originSideCut p i K r :=
    Nat.pos_of_dvd_of_pos (Finset.dvd_prod_of_mem _ hr) (origin_side_purse_pos (by omega) hi.1 K)
  apply le_trans (Nat.pow_le_pow_left (le_trans hh (Nat.pow_le_pow_right hu hv)) _)
  rw [←Nat.pow_mul,originSideCut]
  split
  · rename_i hd
    have ht := (Nat.mem_primeFactors.mp hr).1
    have hx := Nat.div_pos (Nat.le_of_dvd hi.1 hd) (Nat.pow_pos ht.pos)
    refine h.span_repeat_strict hp (lt_of_lt_of_le hp' (Nat.le_mul_of_pos_right _ hx)) ?_ hn
    have h₁ := origin_digit ht.one_lt K
    have h₂ := le_trans (Nat.mul_le_mul_left ((2*p+1)^(s*k)) (by omega : p≤2*p+1))
      (show _ ≤ r^originDigit r K by rw [←Nat.pow_succ];exact h₁)
    rw [←Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ h₂)
    rw [Nat.mul_div_cancel' hd]
    exact hi.2.1.le
  rw [Nat.one_pow]
  exact hy

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_side_purse
#print axioms A211384Rounding.origin_side_purse_covers
