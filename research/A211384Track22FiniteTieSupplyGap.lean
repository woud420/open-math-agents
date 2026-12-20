import A211384Track22FiniteTieSupplyPrice

/-!
# Large new contributions remain outside any two prime deletion rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_increment_two (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n)
    {l : List Nat} (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed p x i)
    (ht : l.length≤2) (hw : x≤w^(k+1)) (hb : 0<b)
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (ha : ∀ y, y<n → x≤(2*p+1)^8*y → (c*b^w)^2≤a y)
    (hc : a u*a v<c*modulus (p*x)) :
    ∃ i, TieStrong p x b k i ∧
      b<tieIncrement p (fee p l*(tieBudget p x (k+1) 8*a x)) i ∧ ∀ j∈l, ¬i∣j := by
  have hp' := hp.1.large
  have hx' : 0<x := by omega
  have hp'' : 0<p := by omega
  let D := tieBudget p x (k+1) 8
  let d := fee p l*(D*a x)
  have hd : 0<d := Nat.mul_pos (fee_pos hp'' hx' hl)
    (Nat.mul_pos (tie_reservoir_pos hp'' hx' _ _) (positive hx'))
  obtain ⟨y,_,hyn,h₁,h₂⟩ := h.tie_two_offsets hp hx' hs hu hv hn ho hl ht
  have h₃ := h.tie_budget_scale hp.1 hx hs h₁ hyn (k+1)
  have h₄ : D^2≤a y := Nat.le_trans (Nat.pow_le_pow_right
    (tie_reservoir_pos hp'' hx' _ _) (by decide : 2≤4)) h₃
  have h₅ := tie_supply_root (ha y hyn h₁) h₄
  have h₆ := Nat.mul_le_mul_left (a x) (Nat.mul_le_mul_left (fee p l) h₅)
  have hh : b^w*d<modulus (p*x) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=c)
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by unfold d;ac_rfl))
      (Nat.le_trans h₆ h₂)) hc
  have ha : a x∣d := Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
  have he : ∃ i∈tieSupply p x d,b<tieIncrement p d i := by
    by_contra! he
    have ht := tie_increment_bound hp.1 hx' hd ha hb he
    have hm : (tieSupply p x d).length≤w := tie_supply_count hp'' hx hw hg (Nat.dvd_mul_left ..)
    exact Nat.not_lt_of_ge (Nat.le_trans ht
      (Nat.mul_le_mul_right d (Nat.pow_le_pow_right hb hm))) hh
  obtain ⟨i,hi,he⟩ := he
  have hv := (tie_supply_iff.mp hi).1
  have hm := Nat.lt_of_lt_of_le he (Nat.le_of_dvd (mul_pos_of_step (Nat.mul_pos hp'' hv))
    (tie_increment_charge hp'' hv))
  refine ⟨i,⟨?_,tie_supply_cut hp'' hx hi hg (Nat.dvd_mul_left ..)⟩,he,?_⟩
  · obtain ⟨hi',hj,hv,ht⟩ := tie_supply_iff.mp hi
    have hu : ¬a (p*i)∣a x := fun h=>ht (Nat.dvd_trans h ha)
    obtain ⟨r,j,hr,hr',hij⟩ := prime_deletion hj hv
    have hr'' := hp.2 _ ⟨hr,Nat.dvd_mul_left_of_dvd ⟨j,hr'⟩ _⟩
    have hn : r≠p := by
      intro h
      subst r
      exact hu (divides (by rw [hr'];exact Nat.mul_dvd_mul_left _ hij))
    have hj' := Nat.pos_of_mul_pos_left (by omega : 0<r*j)
    have h₁ := Nat.mul_lt_mul_of_lt_of_le (by omega : p<r) (Nat.le_of_dvd hj' hij) hj'
    have h₂ : 1< i := by
      have h₃ := (tie_supply_cut hp'' hx hi hg (Nat.dvd_mul_left ..)).1
      by_contra! h
      rw [show i=1 by omega,Nat.one_pow] at h₃
      exact Nat.not_lt_of_ge (Nat.pow_pos hx') h₃
    have h₃ := Nat.mul_le_mul_right i hp'
    exact ⟨h₂,hv,by omega,hu,hm,shift_mult_le (by omega) hm⟩
  intro j hj hv
  apply (tie_supply_iff.mp hi).2.2.2
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hv))
  rw [←quot]
  exact Nat.mul_dvd_mul (fee_dvd hj)
    (Nat.dvd_trans (divides (hl j hj).dvd) (Nat.dvd_mul_left ..))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_increment_two
