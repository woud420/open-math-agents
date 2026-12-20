import A211384Track22FiniteCofaceTailBlock

/-!
# Weighted coprime factors on both sides charging the same primary powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {V W : Nat → Nat}

def TailRows (p q z b d : Nat) (W : Nat → Nat) (l e : Finset Nat) :=
  ∀ r∈l, W r<tailBlock p q z b d l e r ∧
    tailBlock p q z b d l e r∣Nat.gcd (tailDebt p q z b d) (spanRisePart p z r) ∧
    (∀ s∈l,s≠r → Nat.Coprime (tailBlock p q z b d l e r) (tailBlock p q z b d l e s)) ∧
    ∀ t,IsPrime t → t∣tailBlock p q z b d l e r → TailPair p q z b d r t l e

def TailDouble (p q z b d c : Nat) (W V : Nat → Nat) :=
  ∃ l⊆tailFront p z,∃ e⊆tailFront q z,
    CutMin (tailDebt p q z b d) c (tailRow p q z b d) (tailRow q p z b d) W V l e ∧
    TailRows p q z b d W l e ∧ TailRows q p z b d V e l

theorem tail_rows (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (hl : l⊆tailFront p z) (he : e⊆tailFront q z)
    (hh : CutMin (tailDebt p q z b d) c (tailRow p q z b d) (tailRow q p z b d) W V l e) :
    TailRows p q z b d W l e := by
  have hp' := Nat.zero_lt_of_lt hp.large
  intro r hr
  exact ⟨hh.row hr,tail_block_div hp' hl hr,fun _ hs hn=>
    cut_share_coprime (tail_front_pos hp' hl) hs hn,fun _ ht hw=>
      tail_block_pair hp hq hz hb hd hl he hr ht hw⟩

theorem Peak.tail_double (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hc : ¬Nat.Prime z) (hb : 0<b) (hd : 0<d)
    (ht : (2*jointTagBill z b d*cutCost c W V (tailFront p z) (tailFront q z))^2≤a (z-1)) :
    TailDouble p q z b d c W V := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hz' : 0<z := by omega
  obtain ⟨_,ha,ha'⟩ := h.step_resets (by omega) (by omega) hs hf
  have he := tail_row_cover hq hp hz' ha' b d
  rw [tail_debt_swap q p] at he
  obtain ⟨l,hl,e,he,hu⟩ := cut_min (tail_debt_pos (Nat.zero_lt_of_lt hp.large)
    (Nat.zero_lt_of_lt hq.large) hz') (tail_row_cover hp hq hz' ha b d) he
    (W:=W) (V:=V) (b:=c) (cut_primary (h.tail_debt_bound hz hh hc hb hd) ht)
  have hs' := hu.swap
  rw [tail_debt_swap p q] at hs'
  exact ⟨l,hl,e,he,hu,tail_rows hp hq hz' hb hd hl he hu,tail_rows hq hp hz' hb hd he hl hs'⟩

end A211384Rounding
#print axioms A211384Rounding.tail_rows
#print axioms A211384Rounding.Peak.tail_double
