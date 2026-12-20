import A211384Track22FiniteTieCutWeight

/-!
# Recovering both prime-source and polynomial constraints on selected deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_prime_residual (ht : IsPrime t) (hv : 0<v) (hi : t∣residual u v) : t∣u ∧ ¬u∣v := by
  refine ⟨Nat.dvd_trans hi (residual_dvd ..),?_⟩
  intro hd
  have hw := (residual_spec (Nat.pos_of_dvd_of_pos hd hv)).mpr
    (by rwa [Nat.one_mul] : u∣1*v)
  have := Nat.eq_one_of_dvd_one (Nat.dvd_trans hi hw)
  have := ht.large
  omega

theorem tie_margin_clean (h : TieCut x (tieShare 2 q x) k (tieCost 2 q x) l)
    (hx : 0<x) (hd : d∈l) :
    ∃ t, IsPrime t ∧ t∣tieMargin (tieCost 2 q x) l d ∧
      t∣tieShare 2 q x ∧ (∀ i∈l, i≠d → t∣a (2*x)/a (2*i)) := by
  have hv := h.excess hx (tie_cost_pos (by decide) hx) hd
  have h₂ : 0<x/d := Nat.div_pos (Nat.le_of_dvd hx (h.deleted d hd).dvd)
    (Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd hx)
  have h₃ := Nat.pow_pos h₂ (n:=k)
  obtain ⟨t,ht,hh⟩ := prime_factor (by omega : 1<tieMargin (tieCost 2 q x) l d)
  exact ⟨t,ht,hh,Nat.dvd_trans hh (Nat.dvd_trans (residual_dvd ..) (residual_dvd ..)),
    fun _ hi hn=>Nat.dvd_trans hh (tie_cost_cross (by decide) hx hi hn)⟩

theorem tie_cut_product (h : TieCut x (tieShare 2 q x) k (tieCost 2 q x) l)
    (hx : 0<x) :
    tieShare 2 q x≤x^k*(l.map (tieCost 2 q x)).prod := by
  have hp : 0<tiePrimes x l := Nat.pos_of_dvd_of_pos
    (tie_primes_divide hx h.sorted h.deleted (fun _ hd=>Nat.div_dvd_of_dvd (h.deleted _ hd).dvd)) hx
  have hv := Nat.le_of_dvd (tie_cost_positive (p:=2) (q:=q) (by decide) hx (l:=l))
    (tie_join_dvd_product _)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
    (Nat.le_trans h.ready (Nat.mul_le_mul_left _ hv))

end A211384Rounding
#print axioms A211384Rounding.tie_prime_residual
#print axioms A211384Rounding.tie_margin_clean
#print axioms A211384Rounding.tie_cut_product
