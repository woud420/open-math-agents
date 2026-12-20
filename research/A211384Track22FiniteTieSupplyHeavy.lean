import A211384Track22FiniteTieSupplyCut

/-!
# A large discrepancy requires a large greedy multiplier at an uncovered deep source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_supply_heavy (hp : TieLeast p (p*x)) (hx : 1<x) (hy : x≤y^(k+1))
    (hc : (tieOffset p (k+1) t)^((k+2)*(k+1))<x)
    (hb : tieBudget p x (k+1) t*a x∣d) (hd : 0<d) (hv : 0<b)
    (hh : b^y*d<modulus (p*x)) :
    ∃ i∈tieSupply p x d, TieLargeMod p x b i ∧
      x^k< i^(k+1) ∧ (x/i)^(k+1)<x := by
  have hp' := hp.1.large
  have hl : ∀ i∈tieSupply p x d, 0< i := fun _ hi=>(tie_supply_iff.mp hi).1
  have ha : a x∣d := Nat.dvd_trans (Nat.dvd_mul_left ..) hb
  have hm := Nat.le_of_dvd (Nat.mul_pos (tie_greedy_pos (by omega : 0<p) hl) hd)
    (tie_supply_dvd hp.1 (by omega) ha)
  have hg := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh hm)
  obtain ⟨i,hi,ht⟩ := tie_greedy_bound hl (Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right hv (tie_supply_count (by omega : 0<p) hx hy hc hb)) hg)
  obtain ⟨hi',hj,hv,he⟩ := tie_supply_iff.mp hi
  have hc' := tie_supply_cut (by omega : 0<p) hx hi hc hb
  have hu : ¬a (p*i)∣a x := fun h=>he (Nat.dvd_trans h ha)
  obtain ⟨r,j,hr,hr',hij⟩ := prime_deletion hj hv
  have hr'' := hp.2 _ ⟨hr,Nat.dvd_mul_left_of_dvd ⟨j,hr'⟩ _⟩
  have hn : r≠p := by
    intro he
    subst r
    exact hu (divides (by rw [hr'];exact Nat.mul_dvd_mul_left _ hij))
  have h₁ := Nat.mul_lt_mul_of_lt_of_le (by omega : p<r)
    (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*j)) hij) (Nat.pos_of_mul_pos_left (by omega : 0<r*j))
  have h₂ : 1< i := by
    have h₃ := hc'.1
    by_contra! h
    rw [show i=1 by omega,Nat.one_pow] at h₃
    exact Nat.not_lt_of_ge (Nat.pow_pos (by omega : 0<x)) h₃
  have h₃ := Nat.mul_le_mul_right i hp'
  refine ⟨i,hi,⟨h₂,hv,by omega,hu,ht,shift_mult_le (by omega) ht⟩,hc'⟩

end A211384Rounding
#print axioms A211384Rounding.tie_supply_heavy
