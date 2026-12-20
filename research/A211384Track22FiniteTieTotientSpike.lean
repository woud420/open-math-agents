import A211384Track22FiniteTieTotientRate

/-!
# Fresh increments of nearly full average growth per totient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_totient_spike (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x)) (t k : Nat) :
    ∃ i, TieTotientSpike p x v t k i := by
  let D := tieBudget p x (k+1) (t+1)
  let d := D*a x
  let G := tieGain p d (tieSupply p x d)
  have hp' := hp.large
  have hx' : 0<x := by omega
  have hD : 0<D := tie_reservoir_pos (by omega) hx' _ _
  have hd : 0<d := Nat.mul_pos hD (positive hx')
  have hm := tie_gain_supply hp hx' hd (Nat.dvd_mul_left ..)
  have hg : a v < G*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [Nat.mul_comm (a v),Nat.mul_assoc G]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono hu)) (Nat.lt_of_lt_of_le hc hm)
  have hh := Nat.pow_lt_pow_left hg (by omega : t+1≠0)
  rw [Nat.pow_succ (a v),Nat.mul_pow] at hh
  by_contra! he
  have ht := tie_totient_spend (d:=d) (t:=t) hx (by omega : 0<p) (by omega : 0<v) (by
    intro i hi
    exact Nat.le_of_not_lt (fun hv=>he i ⟨hi,hv⟩))
  exact Nat.not_lt_of_ge (Nat.mul_le_mul ht (h.tie_budget_price hp hx hs hv hn (k+1) (t+1))) hh

def TieTotientSurge (p x v t k : Nat) :=
  ∃ i e, 0< i ∧ i<x ∧ i∣x ∧ x^k< i^(k+1) ∧ (x/i)^(k+1)<x ∧
    e∣multiplier (p*i) ∧ e∣K p x ∧ a v^(t*i.totient)<e^((t+1)*(x-x.totient))

theorem TieTotientSpike.surge (h : TieTotientSpike p x v t k i) (hp : 1<p) (hx : 1<x)
    (hc : (tieOffset p (k+1) (t+1))^((k+2)*(k+1))<x) :
    TieTotientSurge p x v t k := by
  obtain ⟨hi,hh,hv,_⟩ := tie_supply_iff.mp h.1
  obtain ⟨ht,he⟩ := tie_supply_cut (by omega : 0<p) hx h.1 hc (Nat.dvd_refl _)
  exact ⟨i,_,hi,hh,hv,ht,he,tie_increment_charge (by omega) hi,
    Nat.dvd_trans (tie_increment_factor (by omega) hi (Nat.dvd_mul_left ..))
      (tie_at_K hp (by omega) hi hh hv),h.2⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_totient_spike
#print axioms A211384Rounding.TieTotientSpike.surge
