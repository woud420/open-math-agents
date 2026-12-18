import A211384Track21GcdBreadth

/-!
# Removing a wide factor restores exact width below the first loss

If r is even, (r−1)(l+1) is an odd multiple just below r(l+1).
For r odd, (r−2)(l+1) works with twice as much room.
The same argument applies to every smaller divisor of l+1.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}
open A211384Direct20

theorem aligned_flat_shift (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hs : s∣l+1) (hi : (2∣r ∧ s<r) ∨ 2*s<r) :
    mult l (s*d)=V ∧ mult s (l*d)=mult s d ∧
      ∀ c, c∣l → mult c (s*d)=mult c d := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hs₀ := Nat.pos_of_dvd_of_pos hs (Nat.succ_pos _)
  have hs₁ : ¬2∣s := by intro hh;have := hh.trans hs;omega
  have hy₀ : (2∣r*(l+1)) ↔ 2∣r :=
    ⟨fun hh => (Nat.prime_two.dvd_mul.mp hh).resolve_right (by omega),
      fun hh => dvd_mul_of_dvd_left hh _⟩
  have hy₁ := dvd_mul_of_dvd_right hs r
  have hy₂ : r*(l+1)=r*l+r := Nat.mul_succ r l
  have hxy := dvd_mul_of_dvd_right hl r
  obtain ⟨y,hy,hy',ho,hw⟩ :
      ∃ y, r*l<y ∧ y<r*(l+1) ∧ ¬2∣y ∧ s∣y := by
    by_cases hh : 2∣r
    · have hr₀ := hy₀.mpr hh
      exact ⟨r*(l+1)-s,by omega,by omega,by omega,Nat.dvd_sub hy₁ dvd_rfl⟩
    have hr₀ := mt hy₀.mp hh
    exact ⟨r*(l+1)-2*s,by omega,by omega,by omega,Nat.dvd_sub hy₁ (dvd_mul_left ..)⟩
  have hh (c : ℕ) (hc : c∣l) := aligned_flat_subrow h f he hb hd hr ht h₀ hy hy' ho hc hw
  have h₁ := hh l dvd_rfl
  have h₂ := factor_identity l s (show 0<d by omega)
  rw [h₁,mul_comm (mult s d)] at h₂
  exact ⟨h₁.trans ((aligned_reduce h f he hb hd hr ht).resolve_left h₀.not_gt).1,
    Nat.eq_of_mul_eq_mul_left (h.size.trans (mult_lower (by omega : 0<d) l)) h₂,hh⟩

theorem aligned_flat_exact (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hi : (2∣r ∧ l+1<r) ∨ 2*(l+1)<r) :
    ExactWidth (l*(l+1)*(q-p)) l V d := by
  obtain ⟨hv,hw,_⟩ := (aligned_reduce h f he hb hd hr ht).resolve_left h₀.not_gt
  have hd' : d<q-p := by rw [ht];simpa using Nat.mul_lt_mul_of_pos_right hr (by omega : 0<d)
  exact ⟨h.limits.2.1,hd,Nat.mul_lt_mul_of_pos_left hd' (Nat.mul_pos h.size (Nat.succ_pos _)),
    hv,hw,(aligned_flat_shift h f he hb hd hr ht h₀ dvd_rfl hi).1⟩

end A211384Track20
#print axioms A211384Track20.aligned_flat_shift
#print axioms A211384Track20.aligned_flat_exact
