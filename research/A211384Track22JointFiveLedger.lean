import A211384Track22JointFiveRates

/-!
# A common bound for all interleavings of four interval endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E H : Nat}

set_option exponentiation.threshold 12000

def fiveWeight (p a b c d : Nat) := if p%3=1 then
  3400*a+2400*b+1900*c+1600*d else 4330*a+2360*b+1720*c+1410*d

def fiveLimit (p B C D E : Nat) :=
  fiveWeight p (B.log2-(B/p).log2) (C.log2-(C/p).log2)
    (D.log2-(D/p).log2) (E.log2-(E/p).log2)

def fiveSum (p B C D E : Nat) :=
  Q p (B/p)*(Q p (C/p)*(Q p (D/p)*Q p (E/p)))

structure FiveLedger (A H p B C D E k : Nat) : Prop where
  top : E≤D ∧ D≤C ∧ C≤B ∧ B≤A
  bot : E/p≤D/p ∧ D/p≤C/p ∧ C/p≤B/p
  large : 10^10≤E/p
  factor : p∣B ∧ p∣C ∧ p∣D ∧ p∣E
  positive : 0<H
  limit : fiveLimit p B C D E ≤ 10000*(9995*k)
  segment : ∀ i j x y, 10^10≤x → x≤y → y≤A →
    FiveTop y i B C D E → FiveTop y j (B/p) (C/p) (D/p) (E/p) → i≤4 → j<i →
    ∃ f, FiveBill A H x y f 1 ∧
      10000*((i-j)*f)≤(fiveBudget p i-fiveBudget p j)*(y.log2-x.log2)

theorem FiveLayout.ledger (h : FiveLayout b p A B C D E)
    (hn : Prior n) (hh : 2*A<n) (hd : HighAt A d)
    (hp' : p<2^(10000*(k+1)+100)) (hk : 100≤k) (ht : ¬3∣p)
    (ho : E≤D ∧ D≤C ∧ C≤B ∧ B≤A) (hb : p∣B ∧ p∣C ∧ p∣D ∧ p∣E) (hs : 10^10≤E/p) :
    FiveLedger A (b^12*Q 2 d) p B C D E k := by
  have hv := h.bounds A (by simp)
  have hv' := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega)) hv.2.2
  have hg := hd.large
  have hl := Nat.div_le_div_right (c:=p) ho.1
  have hm := Nat.div_le_div_right (c:=p) ho.2.1
  have hu := Nat.div_le_div_right (c:=p) ho.2.2.1
  refine ⟨ho,⟨hl,hm,hu⟩,hs,hb,Nat.mul_pos (Nat.pow_pos hv') (q_pos (by decide)
    (by omega)),?_,fun _ _ _ _ => h.interval (hn.five_table hh hv' hd) ht⟩
  have h₁ := five_log_prod (by omega) hb.1 hp'
  have h₂ := five_log_prod (by omega) hb.2.1 hp'
  have h₃ := five_log_prod (by omega) hb.2.2.1 hp'
  have h₄ := five_log_prod (by omega) hb.2.2.2 hp'
  unfold fiveLimit fiveWeight
  split <;> omega

theorem FiveLedger.finish {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : Nat}
    (h : FiveLedger A H p B C D E k)
    (h₁ : FiveBill A H (B/p) B f₁ g₁) (h₂ : FiveBill A H (C/p) C f₂ g₂)
    (h₃ : FiveBill A H (D/p) D f₃ g₃) (h₄ : FiveBill A H (E/p) E f₄ g₄)
    (hl : g₁+(g₂+(g₃+g₄))≤32)
    (hf : 10000*(f₁+(f₂+(f₃+f₄)))≤fiveLimit p B C D E) :
    FiveCharge A H (fiveSum p B C D E) (9995*k) 32 := by
  obtain ⟨_,_,_⟩ := h.bot
  obtain ⟨ha,hb,hc,hd⟩ := h.factor
  have hs := h.large
  have he := h.limit
  exact ((h₁.charge (by omega) ha).combine ((h₂.charge (by omega) hb).combine
    ((h₃.charge (by omega) hc).combine (h₄.charge (by omega) hd)))).cap h.positive (by omega) hl

end A211384Rounding
#print axioms A211384Rounding.FiveLayout.ledger
#print axioms A211384Rounding.FiveLedger.finish
