import A211384Track21GcdShared

/-!
# A second family of first decreases at the same upper product

When k=l+1=r s with r a common factor of k and t, cancellation
transfers the full loss between the factors of k. Refining both
sides yields all odd prime pairs across this split.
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

theorem grid_corner_weak (he : ¬Decrease (l*k*t)) (ht : 1<t)
    (hl : r*x=l) (hk : s*y=k) (hr : 1<r) (hs : 1<s)
    (hx : 0<x) (hy : 0<y) (ho : ¬2∣l ∨ ¬2∣k)
    (hf : mult l (k*t)*B≤ mult l t) :
    mult r (s*(x*(y*t)))*B ≤ mult r (x*(y*t)) := by
  have hk₀ : 0<k := by rw [←hk];exact Nat.mul_pos (by omega) hy
  have ht₀ : 0<t := by omega
  have ht₁ := Nat.mul_pos hk₀ ht₀
  have h₀ : mult x t≤ mult x (k*t) := by
    apply mono_product he hx ht hk₀
    · exact ho.imp_left fun h hh => h (hl ▸ dvd_mul_of_dvd_right hh _)
    have hl' : x<l := by rw [←hl];simpa using Nat.mul_lt_mul_of_pos_right hr hx
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hl' hk₀) ht₀
  have h₁ : mult r (x*t)≤ mult r (x*(y*t)) := by
    rw [mul_left_comm x y]
    apply mono_product he (by omega) (ht.trans_le (Nat.le_mul_of_pos_left _ hx)) hy
    · exact ho.imp (fun h hh => h (hl ▸ dvd_mul_of_dvd_left hh _))
        (fun h hh => h (hk ▸ dvd_mul_of_dvd_right hh _))
    have h₀' : y<k := by rw [←hk];simpa using Nat.mul_lt_mul_of_pos_right hs hy
    rw [show r*y*(x*t)=l*y*t by rw [←hl];ring]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₀'
      (by rw [←hl];exact Nat.mul_pos (by omega) hx)) ht₀
  rw [←hl,scale_factor _ _ ht₀,scale_factor _ _ ht₁,
    show x*(k*t)=s*(x*(y*t)) by rw [←hk];ring] at hf
  apply Nat.le_of_mul_le_mul_right (c:=mult x t) _ (hx.trans_le (mult_lower ht₀ x))
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right B (Nat.mul_le_mul_left _ h₀)).trans
    (hf.trans (Nat.mul_le_mul_right _ h₁))

theorem aligned_odd_pair (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 1<r) (hs : 1<s)
    (hk : r*s=l+1) (ht : q-p=r*d) {i j : ℕ}
    (hx : i*x=r) (hy : j*y=s) (hi : i.Prime) (hj : j.Prime) :
    let z := x*(y*(l*(q-p)))
    First i j z ∧ mult i (j*z)*B ≤ mult i z := by
  intro z
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have ho : ¬2∣r := by intro hh;have := dvd_mul_of_dvd_left hh s;omega
  have hi₀ : ¬2∣i := fun hh => ho (hx ▸ dvd_mul_of_dvd_left hh x)
  have hx₀ := Nat.pos_of_mul_pos_left (show 0< i*x by omega)
  have hy₀ := Nat.pos_of_mul_pos_left (show 0< j*y by omega)
  have ht₀ : 1<l*(q-p) := Nat.lt_of_succ_le (h.grid_gap.1.trans (Nat.le_mul_of_pos_left _ h.size))
  have hz : 1<z := ht₀.trans_le ((Nat.le_mul_of_pos_left _ hy₀).trans
    (Nat.le_mul_of_pos_left _ hx₀))
  have hu : ¬Decrease (r*s*(l*(q-p))) := by rw [hk,←mul_assoc,mul_comm (l+1)];exact he
  obtain ⟨ha,hb',hc⟩ := aligned_shared_loss h f he hb hr hs hk ht
  have hh := grid_corner_weak hu ht₀ hx hy hi.one_lt hj.one_lt hx₀ hy₀ (.inl ho)
    (ha.trans (hb'.trans hc))
  refine ⟨⟨hi,hj,by omega,hz,?_,?_⟩,hh⟩
  · have h₁ := hi.pos.trans_le (mult_lower (Nat.mul_pos hj.pos (show 0<z by omega)) i)
    exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hb h₁) hh
  rw [show i*j*z=r*s*(l*(q-p)) by unfold z;rw [←hx,←hy];ring]
  exact hu

end A211384Track20
#print axioms A211384Track20.grid_corner_weak
#print axioms A211384Track20.aligned_odd_pair
