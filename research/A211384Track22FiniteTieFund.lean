import A211384Track22FiniteTieWeightedResult
import A211384Track22FiniteSpanLoad

/-!
# Independent charges from earlier divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieFund (p b : Nat) : List Nat → Nat
  | [] => b
  | i::l => residual (a (p*i)) (tieFund p b l)*tieFund p b l

theorem tie_fund_dvd (hp : 0<p) (hl : ∀ i∈l, 0< i) :
    tieFund p b l ∣ y ↔ b∣y ∧ ∀ i∈l, a (p*i)∣y := by
  induction l with
  | nil => simp [tieFund]
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    have ha := positive (Nat.mul_pos hp hd)
    rw [List.forall_mem_cons,tieFund]
    constructor
    · intro hv
      have hg := (ih ht).mp (Nat.dvd_trans (Nat.dvd_mul_left ..) hv)
      exact ⟨hg.1,Nat.dvd_trans ((residual_spec ha).mp (Nat.dvd_refl _)) hv,hg.2⟩
    rintro ⟨hb,hd',hv⟩
    obtain ⟨c,hc⟩ := (ih ht).mpr ⟨hb,hv⟩
    rw [hc,Nat.mul_comm _ c] at hd' ⊢
    exact Nat.mul_dvd_mul_right ((residual_spec ha).mpr hd') _

theorem tie_fund_base (hp : 0<p) (hl : ∀ i∈l, 0< i) :
    b∣tieFund p b l ∧ ∀ i∈l, a (p*i)∣tieFund p b l :=
  (tie_fund_dvd hp hl).mp (Nat.dvd_refl _)

theorem tie_fund_pos (hp : 0<p) (hb : 0<b) (hl : ∀ i∈l, 0< i) :
    0<tieFund p b l := by
  induction l with
  | nil => exact hb
  | cons d l ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    rw [tieFund]
    exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos hp hd))) (ih ht)

end A211384Rounding
#print axioms A211384Rounding.tie_fund_dvd
#print axioms A211384Rounding.tie_fund_base
#print axioms A211384Rounding.tie_fund_pos
