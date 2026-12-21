import A211384Track22FiniteCofaceMirrorRefund

/-!
# Propagation to the rows obtained by deleting two primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def MirrorTrace (p z d : Nat) (l : Finset Nat) :=
  l.Nonempty ∧ l⊆tailFront p z ∧
  let B := Nat.lcmUpto (tailGoal z)
  TailRows p p z B d (tailWeight z) l (tailFront p z) ∧
  ∀ r∈l,
    MirrorRise p z r d (mirrorBlock p z B d l r) ∧
    tailWeight z r*mirrorDue p z r l<mirrorBlock p z B d l r ∧
    tailWeight z r<mirrorRefund p z r l ∧
    Nat.Coprime (mirrorBlock p z B d l r) (mirrorRefund p z r l)

theorem Peak.mirror_trace (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hc : ¬Nat.Prime z) (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z) :
    ∃ l,MirrorTrace p z d l := by
  obtain ⟨l,hl⟩ := h.mirror_select hz hs hf hh hc hu hd hd'
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have ht := hl.rows h.pair.left (Nat.zero_lt_of_lt h.base) (Nat.lcmUpto_pos _) hd
  refine ⟨l,hl.2.used (Nat.pow_pos (Nat.zero_lt_of_lt h.base)),hl.1,ht,?_⟩
  intro r hr
  have ha := h.mirror_row hc hd hl.1 ht hr
  exact ⟨ha,hl.due hp hr,hl.refund hp hr ha⟩

theorem MirrorTrace.smaller (h : MirrorTrace p z d l) (hp : IsPrime p)
    (hm : ¬OriginAnyCollision p z b) (hr : r∈l) :
    tailWeight z r<mirrorLayer p z r l*mirrorAllowance b (p*p*z)^4 := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv : 0<mirrorAllowance b (p*p*z) := Nat.pow_pos (Nat.lcmUpto_pos _)
  exact lt_of_lt_of_le (h.2.2.2 r hr).2.2.1
    (Nat.le_of_dvd (Nat.mul_pos (mirror_layer_pos hp' h.2.1 hr) (Nat.pow_pos hv))
      (mirror_refund_route hp h.2.1 hr hm))

end A211384Rounding
#print axioms A211384Rounding.Peak.mirror_trace
#print axioms A211384Rounding.MirrorTrace.smaller
