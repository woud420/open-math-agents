import A211384Track22FiniteTieFundPeak

/-!
# The portion of each cost unpaid by every other selected deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieJoin (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | d::l => Nat.lcm (f d) (tieJoin f l)

def tieExcept (f : Nat → Nat) (l : List Nat) (d : Nat) :=
  tieJoin f (l.filter (· != d))

def tieMargin (f : Nat → Nat) (l : List Nat) (d : Nat) :=
  residual (f d) (tieExcept f l d)

theorem tie_join_dvd (f : Nat → Nat) :
    tieJoin f l∣b ↔ ∀ d∈l, f d∣b := by
  induction l with
  | nil => simp [tieJoin]
  | cons d l ih =>
    rw [tieJoin,List.forall_mem_cons,←ih]
    exact ⟨fun h=>⟨Nat.dvd_trans (Nat.dvd_lcm_left ..) h,
      Nat.dvd_trans (Nat.dvd_lcm_right ..) h⟩,fun h=>Nat.lcm_dvd h.1 h.2⟩

theorem tie_join_dvd_product (f : Nat → Nat) :
    tieJoin f l ∣ (l.map f).prod := (tie_join_dvd _).mpr fun _ hd=>tie_charges_dvd _ hd

theorem tie_join_scale (f : Nat → Nat) (hd : d∈l) (hf : 0<f d) :
    tieJoin f l=tieMargin f l d*tieExcept f l d := by
  apply Nat.dvd_antisymm
  · apply (tie_join_dvd _).mpr
    intro j hj
    by_cases he : j=d
    · subst j
      exact (residual_spec hf).mp (Nat.dvd_refl _)
    exact Nat.dvd_trans ((tie_join_dvd f).mp (Nat.dvd_refl _)
      j (List.mem_filter.mpr ⟨hj,by simp [he]⟩ : j∈l.filter (· != d))) (Nat.dvd_mul_left ..)
  have he : tieExcept f l d∣tieJoin f l := (tie_join_dvd f).mpr fun j hj=>
    (tie_join_dvd f).mp (Nat.dvd_refl _) j (List.mem_filter.mp hj).1
  obtain ⟨c,hc⟩ := he
  have hv := (tie_join_dvd f).mp (Nat.dvd_refl _) _ hd
  rw [hc,Nat.mul_comm _ c] at hv ⊢
  exact Nat.mul_dvd_mul_right ((residual_spec hf).mpr hv) _

theorem tie_join_pos (f : Nat → Nat) (hf : ∀ d∈l, 0<f d) :
    0<tieJoin f l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons d l ih =>
    obtain ⟨hd,hf⟩ := List.forall_mem_cons.mp hf
    exact Nat.lcm_pos hd (ih hf)

end A211384Rounding
#print axioms A211384Rounding.tie_join_dvd
#print axioms A211384Rounding.tie_join_dvd_product
#print axioms A211384Rounding.tie_join_scale
#print axioms A211384Rounding.tie_join_pos
