import A211384Track22FiniteTieSlice

/-!
# Separate sets of earlier indices for distinct marked deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieBase (p q x : Nat) (l : List Nat) (d : Nat) :=
  tieExcept (tieCost p q x) l d*(K p (q*x)*a x)

def tieRows (p q x : Nat) (l : List Nat) (d : Nat) :=
  tieSlice p d (tieBase p q x l d)

theorem tie_rows_dvd (hp : IsPrime p) (hq : 1<q) (hx : 0<x) (hd : Removed p x d) :
    tieMargin (tieCost p q x) l d ∣ tieGreedy p (tieRows p q x l d) := by
  have hp' := hp.large
  have hv := Nat.pos_of_dvd_of_pos hd.dvd hx
  have hu := positive (Nat.mul_pos (by omega : 0<p) hv)
  rw [tieMargin,tie_cost_term hp' hq hx hd,←residual_cancel hu,Nat.mul_comm (K p (q*x)*a x)]
  exact tie_slice_dvd hp hv (Nat.dvd_trans (divides hd.dvd)
    (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)))

theorem tie_rows_exclude (hp : 1<p) (hq : 1<q) (hx : 0<x) (hd : Removed p x d)
    (he : Removed p x j) (hj : j∈l) (hne : j≠d) (hi : i∈tieRows p q x l d) :
    ¬i∣j := by
  have hh := ((tie_slice_iff (Nat.pos_of_dvd_of_pos hd.dvd hx)).mp hi).2.2
  have hv : tieCost p q x j∣tieExcept (tieCost p q x) l d :=
    (tie_join_dvd _).mp (Nat.dvd_refl _) _ (List.mem_filter.mpr ⟨hj,by simp [hne]⟩)
  rw [tie_cost_term hp hq hx he] at hv
  have hu := (residual_spec (positive (Nat.mul_pos (by omega : 0<p)
    (Nat.pos_of_dvd_of_pos he.dvd hx)))).mp hv
  exact fun hv=>hh (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hv)) hu)

theorem tie_rows_unique (hp : 1<p) (hq : 1<q) (hx : 0<x) (hd : Removed p x d)
    (he : Removed p x j) (hj : j∈l) (hne : j≠d) (hi : i∈tieRows p q x l d) :
    i∉tieRows p q x l j := by
  intro hv
  exact tie_rows_exclude hp hq hx hd he hj hne hi
    ((tie_slice_iff (Nat.pos_of_dvd_of_pos he.dvd hx)).mp hv).2.1

theorem tie_rows_full (hp : 1<p) (hq : 1<q) (hx : 0<x) (hd : Removed p x d)
    (he : Removed p x j) (hj : j∈l) (hne : j≠d) (hi : i∈tieRows p q x l d)
    (hu : (x/j)^k∣x) : (x/j)^k∣i := by
  have hv := Nat.dvd_trans ((tie_slice_iff (Nat.pos_of_dvd_of_pos hd.dvd hx)).mp hi).2.1 hd.dvd
  obtain ⟨c,hc⟩ := hv
  obtain ⟨s,hs,hsp,hh⟩ := he
  have hs' := hs.large
  have ht : x/j=s := by rw [hh,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*j))]
  rw [ht] at hu ⊢
  have hh' : ¬s∣c := by
    rintro ⟨u,hv⟩
    rw [hv,Nat.mul_left_comm] at hc
    exact tie_rows_exclude hp hq hx hd ⟨s,hs,hsp,hh⟩ hj hne hi ⟨u,Nat.mul_left_cancel
        (by omega : 0<s) (hh.symm.trans hc)⟩
  rw [hc] at hu
  exact ((hs.coprime_of_not_dvd hh').pow_left k).dvd_of_dvd_mul_right hu

end A211384Rounding
#print axioms A211384Rounding.tie_rows_dvd
#print axioms A211384Rounding.tie_rows_exclude
#print axioms A211384Rounding.tie_rows_unique
#print axioms A211384Rounding.tie_rows_full
