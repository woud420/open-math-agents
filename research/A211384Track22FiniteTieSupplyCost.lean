import A211384Track22FiniteTieSupplyFamily

/-!
# Funding every private contribution from an explicit growth condition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_private_triple (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n)
    (hw : x≤w^(k+1)) (hb : 0<b)
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (ha : ∀ y, y<n → x≤(2*p+1)^8*y → (c*(b^w)^x.log2)^2≤a y)
    (hc : a u*a v<c*modulus (p*x)) :
    TiePrivateTriple p x b k := by
  have hp' := hp.1.large
  have hp'' : 0<p := by omega
  have hx' : 0<x := by omega
  let D := tieBudget p x (k+1) 8
  let d := D*a x
  have hd : 0<d := Nat.mul_pos (tie_reservoir_pos hp'' hx' _ _) (positive hx')
  have hd' : a x∣d := Nat.dvd_mul_left ..
  obtain ⟨l,hl,hh⟩ := tie_supply_chosen hp.1 hx' hd' hd (Nat.pow_pos hb (n:=w))
  apply hl.private_family hp hx hb hw hg (Nat.dvd_refl _) hd hh
  by_contra! ht
  obtain ⟨y,_,hyn,h₁,h₂⟩ := h.tie_two_offsets hp hx' hs hu hv hn hl.1 hl.2.1 (by omega)
  have h₃ := h.tie_budget_scale hp.1 hx hs h₁ hyn (k+1)
  have h₄ : D^2≤a y := Nat.le_trans (Nat.pow_le_pow_right
    (tie_reservoir_pos hp'' hx' _ _) (by decide : 2≤4)) h₃
  have h₅ := tie_supply_root (ha y hyn h₁) h₄
  have h₆ := Nat.mul_le_mul_left (a x) (Nat.mul_le_mul_left (fee p l) h₅)
  have hm : tieFund p d l∣fee p l*d := by
    apply (tie_fund_dvd hp'' (fun _ hi=>Nat.pos_of_dvd_of_pos (hl.2.1 _ hi).dvd hx')).mpr
    refine ⟨Nat.dvd_mul_left ..,?_⟩
    intro i hi
    rw [←quot]
    exact Nat.mul_dvd_mul (fee_dvd hi) (Nat.dvd_trans (divides (hl.2.1 _ hi).dvd) hd')
  have h₇ := Nat.le_of_dvd (Nat.mul_pos (fee_pos hp'' hx' hl.2.1) hd) hm
  have h₈ := Nat.le_trans hl.2.2 (Nat.mul_le_mul (Nat.pow_le_pow_right
    (Nat.pow_pos hb) (Nat.sub_le ..)) h₇)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ h₈)
    (Nat.le_trans (Nat.le_of_eq (by unfold d;ac_rfl)) (Nat.le_trans h₆ h₂))) hc

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_private_triple
