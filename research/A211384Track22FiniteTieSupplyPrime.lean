import A211384Track22FiniteTieSupplyHeavy

/-!
# A deep high multiplier survives two arbitrary prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieStrong (p x b k i : Nat) :=
  TieLargeMod p x b i ∧ x^k< i^(k+1) ∧ (x/i)^(k+1)<x

theorem tie_supply_root (hu : u^2≤y) (hv : v^2≤y) : u*v≤y := by
  have hh := Nat.mul_le_mul hu hv
  rw [←Nat.mul_pow,←Nat.pow_two] at hh
  exact Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left he (by decide)))

theorem Prior.tie_supply_two (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n)
    {l : List Nat} (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed p x i)
    (ht : l.length≤2) (hw : x≤w^(k+1)) (hb : 0<b)
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (ha : ∀ y, y<n → x≤(2*p+1)^8*y → (c*b^w)^2≤a y)
    (hc : a u*a v<c*modulus (p*x)) :
    ∃ i, TieStrong p x b k i ∧ ∀ j∈l, ¬i∣j := by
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
  obtain ⟨i,hi,he⟩ := tie_supply_heavy hp hx hw hg (Nat.dvd_mul_left ..) hd hb hh
  refine ⟨i,he,?_⟩
  intro j hj hv
  apply (tie_supply_iff.mp hi).2.2.2
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hv))
  rw [←quot]
  exact Nat.mul_dvd_mul (fee_dvd hj)
    (Nat.dvd_trans (divides (hl j hj).dvd) (Nat.dvd_mul_left ..))

end A211384Rounding
#print axioms A211384Rounding.tie_supply_root
#print axioms A211384Rounding.Prior.tie_supply_two
