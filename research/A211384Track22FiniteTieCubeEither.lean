import A211384Track22FiniteTieCubeThird

/-!
# A forced multiplier or a large fresh reduced quotient at three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieThirdSpike (p x v k : Nat) :=
  p=2 ∧ 3∣x ∧ (a v).log2^3<
    ((residual (a (p*(x/3))) (tiePurse p x k)).log2+1)^3*3^4

theorem Prior.tie_spike (h : Prior n) (hp : TieLeast p (p*x)) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x)) (k : Nat) :
    TieThirdSpike p x v k ∨ ∃ i, TieSpike p x v k i := by
  by_cases hg : p≠2 ∨ ¬3∣x
  · exact .inr (h.tie_gain_spike hp hx hs hu hv hn hc k hg)
  push Not at hg
  by_contra! he
  have hp' := hp.1.large
  have hx' : 0<x := by omega
  let D := tieBudget p x (k+1) 16
  let d := tiePurse p x k
  let e := residual (a (p*(x/3))) d
  let G := tieGain p (e*d) (tieSupply p x (e*d))
  have hD : 0<D := tie_reservoir_pos (by omega) hx' _ _
  have hd : 0<d := Nat.mul_pos hD (positive hx')
  have hd' : a x∣d := Nat.dvd_mul_left ..
  have he' := (tie_gain_cover_three hx' (by omega : 0<p) hd' hg.2).2.1
  have hm := tie_gain_supply hp.1 hx' (Nat.mul_pos (show 0<e from he') hd)
    (Nat.dvd_trans hd' (Nat.dvd_mul_left ..))
  have h₁ := tie_gain_pay_three hx' hp hd' hg.2 (e:=e) rfl
    (y:=(a v).log2) (Nat.le_of_not_lt (fun hh=>he.1 ⟨hg.1,hg.2,hh⟩))
    (fun i hi=>Nat.le_of_not_lt (fun hh=>he.2 i ⟨hi,hh⟩))
  have hg : a v < e*G*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [Nat.mul_comm (a v)]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono hu))
    apply Nat.lt_of_lt_of_le hc
    exact Nat.le_trans hm (Nat.le_of_eq (by unfold G d tiePurse D;ring))
  have ht : D^125≤a v^8 := by
    apply Nat.le_trans (Nat.pow_le_pow_right hD (by decide : 125≤16*8))
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (h.tie_budget_price hp.1 hx hs hv hn (k+1) 16) _
  have hh := Nat.pow_lt_pow_left hg (by decide : 125≠0)
  rw [Nat.mul_pow,show a v^125=a v^117*a v^8 by rw [←Nat.pow_add]] at hh
  exact Nat.not_lt_of_ge (Nat.mul_le_mul
    (Nat.le_trans h₁ (Nat.pow_le_pow_left (Nat.log2_self_le (positive (by omega : 0<v)).ne') _))
    ht) hh

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_spike
