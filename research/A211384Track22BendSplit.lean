import A211384Track22BendCarry

/-!
# A common prime loss must move to a smaller base or use two different prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def retained (p z t r x : Nat) :=
  IsPrime r ∧ r≠p ∧ z=r*x ∧ 1<x ∧ Nat.Coprime t (Q r (p*x)) ∧
  (∀ k, t^k∣Q p z → t^k*G p r x ∣ Q p x) ∧ Q p x≤Q p z

theorem Peak.retain (h : Peak p q z) (hz : 3≤z) (hc : ¬IsPrime z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z))
    (ht : IsPrime t) (hd : t∣G p q z) : ∃ r x, retained p z t r x := by
  obtain ⟨r,x,hr,he,hh,hx,hn,hv,_⟩ := h.escape hz hc hs hf ht hd
  subst z
  have hp := h.pair.left.large
  have hl := h.chain hr (by omega) hx
  exact ⟨r,x,hr,he,rfl,hx,reverse_coprime hp hr.large hx ht hv hn,
    fun _ => escape_power hp hr.large hx ht hn,Nat.le_trans hl.1 hl.2⟩

theorem Peak.split (h : Peak p q z) (hz : 3≤z) (hc : ¬IsPrime z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z))
    (ht : IsPrime t) (hd : t∣lossDiv p q z) :
    (∃ r x, retained p z t r x ∧ retained q z t r x ∧
      t∣lossDiv p q x ∧ Q p x<Q p (q*x) ∧ Q q x<Q q (p*x)) ∨
    (∃ r x s y, retained p z t r x ∧ retained q z t s y ∧ r≠s ∧ p≠q) := by
  have hp := h.pair.left.large
  have hg := Nat.dvd_trans hd (loss_common (by omega : 0<p) (by omega : 0<z))
  obtain ⟨r,x,hu⟩ := h.retain hz hc hs hf ht hg
  by_cases hv : retained q z t r x
  · left
    refine ⟨r,x,hu,hv,?_⟩
    obtain ⟨hr,_,he,hx,hg',_⟩ := hu
    subst z
    exact h.carry hr hx ht.large hd hg' hv.2.2.2.2.1
  have hn : p≠q := by intro he;subst q;exact hv hu
  obtain ⟨_,_,he₁,he₂⟩ := (h.crossing hz).triple_reset hs hf
  have hf' := (h.symm.crossing hz).reset he₂ he₁ (proposal_pos (a:=a) (i:=z) (d:=1) (z:=z))
  rw [G,Nat.gcd_comm] at hg
  obtain ⟨s,y,hw⟩ := h.symm.retain hz hc (share_swap hs) hf' ht hg
  refine Or.inr ⟨r,x,s,y,hu,hw,?_,hn⟩
  intro he
  subst s
  have := hu.1.large
  have he' := Nat.mul_left_cancel (by omega : 0<r) (hu.2.2.1.symm.trans hw.2.2.1)
  subst y
  exact hv hw

end A211384Rounding
#print axioms A211384Rounding.Peak.retain
#print axioms A211384Rounding.Peak.split
