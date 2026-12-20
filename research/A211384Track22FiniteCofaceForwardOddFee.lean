import A211384Track22FiniteCofaceForwardReserve

/-!
# A fourth power bound in a short interval for odd indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem Prior.forward_odd_fee (h : Prior n) (hw : w<n) (ht : TieLeast p (p*x))
    (hs : SmallFour (p*x)) (hx : 1<x) (hp : 3≤p)
    (hd : 3*(p*x)≤4*w) (hl : ∀ i∈l, Removed p x i)
    (ho : l.Pairwise (· > ·)) (hc : l.length≤6) :
    (fee p l*a x)^2*a (Nat.sqrt (p*x))^5≤a w^8 := by
  have h₀ := Nat.mul_le_mul hp hx
  have hv := forward_reserve_two ht hs (by omega) hl ho hc hd (by omega)
  have hh := h.forward_collect hw ht hs (by omega) hp hd hl
  have hu := h.forward_pay hw ht hx hp hd hl ho hc
  calc
    _ ≤ (fee p l*a x)^2*((l.map a).prod*a w^(6-l.length)) := Nat.mul_le_mul_left _ hv
    _ = (fee p l^2*(l.map a).prod)*a x^2*a w^(6-l.length) := by ring
    _ ≤ (forwardWeights p x l*a w^l.length)*a x^2*a w^(6-l.length) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
    _ = forwardWeights p x l*a x^2*(a w^l.length*a w^(6-l.length)) := by ring
    _ ≤ a w^2*(a w^l.length*a w^(6-l.length)) := Nat.mul_le_mul_right _ hu
    _ = _ := by rw [←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le hc]

theorem forward_base_fee (hp : IsPrime p) (hx : 0<x) (ho : l.Pairwise (· > ·))
    (he : ∀ i, i∈l ↔ Removed p x i) :
    modulus (p*x)≤fee p l*a x ∧ l.length+1≤(p*x).primeFactors.card := by
  have hl : ∀ i∈l, Removed p x i := fun _ hi=>(he _).mp hi
  have hv : K p x∣fee p l := by
    by_contra hh
    obtain ⟨r,y,hr,ho',hy,hd⟩ := factor_missing hp hx hh
    exact hd (Nat.dvd_trans (residual_dvd ..) (fee_dvd ((he y).mpr ⟨r,hr,ho',hy⟩)))
  rw [←pitch hp.large hx]
  exact ⟨Nat.mul_le_mul_right _ (Nat.le_of_dvd (fee_pos (Nat.zero_lt_of_lt hp.large) hx hl) hv),
    delete_card hp hx ho hl⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_odd_fee
#print axioms A211384Rounding.forward_base_fee
