import A211384Track22FiniteTieFreeInitial

/-!
# Allocating a separate power bound to every prime in a finite set
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tiePrimePrice (S : Finset Nat) (f : Nat → Nat) :=
  ∏ t ∈ S, t^(Nat.log t (f t))

theorem tie_price_pos {S : Finset Nat} {f : Nat → Nat} (hs : ∀ t∈S, IsPrime t) :
    0<tiePrimePrice S f :=
  Finset.prod_pos (fun t ht=>Nat.pow_pos (by have := (hs t ht).large;omega))

theorem tie_price_le {S : Finset Nat} {f : Nat → Nat} (hf : ∀ t∈S, 0<f t) :
    tiePrimePrice S f≤∏ t ∈ S, f t :=
  Finset.prod_le_prod' (fun t ht=>Nat.pow_log_le_self t (hf t ht).ne')

theorem tie_price_power {S : Finset Nat} {f : Nat → Nat} (ht : IsPrime t)
    (hu : 0<u) (hh : t∣residual u (tiePrimePrice S f)) :
    ∃ j, t^j∣u ∧ (t∈S → f t<t^j) ∧ 0<j := by
  by_cases he : t∈S
  · exact ⟨_,tie_extra_power ht hu hh (Finset.dvd_prod_of_mem
      (fun r=>r^(Nat.log r (f r))) he),fun _=>Nat.lt_pow_succ_log_self ht.large _,by omega⟩
  exact ⟨1,by rw [Nat.pow_one];exact Nat.dvd_trans hh (residual_dvd ..),
    fun ht=>False.elim (he ht),by decide⟩

theorem tie_residual_mono (hu : 0<u) (hv : 0<v) (hh : u∣v) :
    residual u b∣residual v b :=
  (residual_spec hu).mpr (Nat.dvd_trans hh ((residual_spec hv).mp (Nat.dvd_refl _)))

end A211384Rounding
#print axioms A211384Rounding.tie_price_pos
#print axioms A211384Rounding.tie_price_le
#print axioms A211384Rounding.tie_price_power
#print axioms A211384Rounding.tie_residual_mono
