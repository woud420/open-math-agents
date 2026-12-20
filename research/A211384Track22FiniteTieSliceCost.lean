import A211384Track22FiniteTieSliceCover

/-!
# All unselected contributions divide a single polynomially bounded integer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieHits.pays (h : TieHits p q x b l) (hp : IsPrime p) (hq : 1<q)
    (hx : 0<x) (hm : a (p*x)=modulus (p*x)) (hl : ∀ d∈l, Removed p x d) :
    tieShare p q x∣b^(x.log2+1)*fee p l := by
  let c := K p (q*x)*a x
  have ht := tie_chain_top (b:=b) hp hx Nat.lt_log2_self
    (Nat.dvd_trans (Nat.dvd_mul_left (a x) (K p (q*x))) (Nat.dvd_mul_left c (fee p l)))
  have hh : modulus (p*x)∣b^(x.log2+1)*(fee p l*c) := by
    apply ht
    intro i hi he hv hf
    by_contra! hn
    obtain ⟨d,hd,hu⟩ := h _ ⟨hi,he,hv,fun hw=>hf (Nat.dvd_trans hw
      (Nat.dvd_mul_left ..)),hn⟩
    apply hf
    apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hu))
    rw [←quot]
    exact Nat.mul_dvd_mul (fee_dvd hd)
      (Nat.dvd_trans (divides (hl d hd).dvd) (Nat.dvd_mul_left ..))
  unfold c at hh
  have hp' := hp.large
  rw [←hm,←quot,←Nat.mul_assoc (fee p l),←Nat.mul_assoc _ (_ * _),
    ←Nat.mul_assoc _ (fee p l)] at hh
  rw [tie_share_pitch hp' hq hx]
  exact (residual_spec (q_pos (by omega) hx)).mpr
    (Nat.dvd_of_mul_dvd_mul_right (positive hx) hh)

theorem TieMinimal.weight (h : TieMinimal p q x b l) (hp : IsPrime p) (hq : 1<q)
    (hx : 0<x) (hm : a (p*x)=modulus (p*x)) (hb : 0<b) (hk : b≤2^k) :
    tieShare p q x≤b*x^k*fee p l := by
  have hp' := hp.large
  have hv := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb)
    (fee_pos (by omega : 0<p) hx h.deleted)) (h.hits.pays hp hq hx hm h.deleted)
  exact Nat.le_trans hv (Nat.mul_le_mul_right _ (tie_chain_power hx hk))

end A211384Rounding
#print axioms A211384Rounding.TieHits.pays
#print axioms A211384Rounding.TieMinimal.weight
