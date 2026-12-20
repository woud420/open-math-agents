import A211384Track22FiniteTieCubeSupply

/-!
# A disproportionately large fresh multiplier at an arbitrarily deep source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tiePurse (p x k : Nat) := tieBudget p x (k+1) 16*a x

def TieSpike (p x v k i : Nat) :=
  i∈tieSupply p x (tiePurse p x k) ∧
    (a v).log2^3 < ((tieIncrement p (tiePurse p x k) i).log2+1)^3*(x/i)^4

theorem Prior.tie_gain_spike (h : Prior n) (hp : TieLeast p (p*x)) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x)) (k : Nat) (hg : p≠2 ∨ ¬3∣x) :
    ∃ i, TieSpike p x v k i := by
  let d := tiePurse p x k
  let l := tieSupply p x d
  have hh : a x∣d := Nat.dvd_mul_left ..
  by_contra! he
  have ht := tie_gain_bound (by omega : 0<x) (l:=l)
    (fun i hi=>⟨(tie_supply_iff.mp hi).1,(tie_supply_iff.mp hi).2.2.1⟩)
    (tie_supply_order ..) p d (y:=(a v).log2) (by
      intro i hi
      obtain ⟨ha,hb,hc⟩ := tie_gain_odd hp hi hh
      refine ⟨ha,hb,?_⟩
      intro h₁
      exact False.elim ((hg.resolve_left (not_not.mpr (hc h₁)))
        (Nat.dvd_trans h₁ (Nat.div_dvd_of_dvd (tie_supply_iff.mp hi).2.2.1)))) (by
          intro i hi
          exact Nat.le_of_not_lt (fun hu=>he i ⟨hi,hu⟩))
  exact Nat.not_lt_of_ge (Nat.le_trans ht
    (Nat.pow_le_pow_left (Nat.log2_self_le (positive (by omega : 0<v)).ne') _))
    (h.tie_gain_output hp.1 hx hs (term_mono hu) hv hn hc (k+1))

theorem TieSpike.factor (h : TieSpike p x v k i) (hp : 1<p) (hx : 1<x)
    (hc : (tieOffset p (k+1) 16)^((k+2)*(k+1))<x) :
    0< i ∧ i<x ∧ i∣x ∧ x^k< i^(k+1) ∧ (x/i)^(k+1)<x ∧
    ∃ e, e∣multiplier (p*i) ∧ e∣K p x ∧
      (a v).log2^3 < (e.log2+1)^3*(x/i)^4 := by
  obtain ⟨hi,hh,hv,_⟩ := tie_supply_iff.mp h.1
  obtain ⟨ht,he⟩ := tie_supply_cut (by omega : 0<p) hx h.1 hc (Nat.dvd_refl _)
  exact ⟨hi,hh,hv,ht,he,_,tie_increment_charge (by omega) hi,
    Nat.dvd_trans (tie_increment_factor (by omega) hi (Nat.dvd_mul_left ..))
      (tie_at_K hp (by omega) hi hh hv),h.2⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_gain_spike
#print axioms A211384Rounding.TieSpike.factor
