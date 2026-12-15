import A211384ScaleJointDefect

/-!
# The two increments force a much larger earlier one

Write P=(a(x)−a(t))(a(y)−a(z))>1. If xy≤n and P a(n)≤a(x)a(y),
some i<min(x,y) satisfies a(i)−a(i−1)>2P.
In the adjacent case every prime power dividing a(i) is at most
a(i)−a(i−1)−P, and a(i)≤(a(i)−a(i−1)−2P)(a(i)−a(i−1)−P).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {x y n t i z P : ℕ}

theorem fast_prior (ht : 0<t) (hl : t<x) (hz : z<y) (hy : 2≤y)
    (ho : y≤x) (hxy : x*y≤n) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    mult (y-1) x*((a x-a t)*(a y-a z))<a (y-1) := by
  let D := a x-a t
  let E := a y-a z
  let U := mult y x
  let V := mult (y-1) x
  have hd : 0<D := Nat.sub_pos_of_lt (increasing hl)
  have he : 0<E := Nat.sub_pos_of_lt (increasing hz)
  have hx : 0<x := by omega
  have hu : 0<U := (show 0<y by omega).trans_le (mult_lower hx _)
  have h₀ : U*(D*E)≤a y := gap_upper ht hl hxy hs
  change V*(D*E)<a (y-1)
  rcases (show 1≤E by omega).eq_or_lt with h|h
  · rw [←h,mul_one]
    exact prior_fall ht hl hz hy hxy hg hs
  have h₁ : U*D<a y := by
    rw [←mul_assoc] at h₀
    exact (show U*D<U*D*E by simpa using
      Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hu hd)).trans_le h₀
  have h₂ := increasing.monotone (show t≤x-1 by omega)
  have h₃ := gap_step (show x-1<x by omega) (show 0<y by omega)
    ((Nat.mul_le_mul_left _ (show a x-a (x-1)≤D by unfold D;omega)).trans_lt h₁)
  have h₄ : V<mult y (x-1) := predecessor_order hy ho
  have h₅ : V+2≤U := by change mult y (x-1)<U at h₃;omega
  have h₆ := (Nat.mul_le_mul_right (D*E) h₅).trans h₀
  rw [add_mul,two_mul] at h₆
  have h₇ := increasing.monotone (show z≤y-1 by omega)
  have h₈ : a y≤a (y-1)+E := by unfold E;omega
  have h₉ := Nat.le_mul_of_pos_left E hd
  omega

def FastRise (i x P : ℕ) : Prop :=
  2 ≤ i ∧ a (i-1)≤mult (i-1) x*P ∧ mult i x*P<a i ∧
    mult (i-1) x<mult i (x-1) ∧ mult i (x-1)<mult i x ∧
    2*P<a i-a (i-1)

theorem fast_source (ht : 0<t) (hl : t<x) (hz : z<y) (hy : 2≤y)
    (ho : y≤x) (hxy : x*y≤n) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    ∃ i, i<y ∧ FastRise i x ((a x-a t)*(a y-a z)) := by
  let P := (a x-a t)*(a y-a z)
  have hp : 1<P := hg
  have h₀ := fast_prior ht hl hz hy ho hxy hg hs
  have h : ∃ i, 0 < i ∧ mult i x*P<a i := ⟨y-1,by omega,h₀⟩
  let i := Nat.find h
  obtain ⟨hi,hi'⟩ := Nat.find_spec h
  change 0 < i at hi
  change mult i x*P<a i at hi'
  have h₁ : i≤y-1 := Nat.find_min' h ⟨by omega,h₀⟩
  have h₂ : 2 ≤ i := by
    by_contra! hi''
    have h₃ := Nat.mul_pos (hi.trans_le (mult_lower (show 0<x by omega) i))
      (show 0<P by omega)
    have h₄ : a i=1 := by rw [show i=1 by omega];decide
    omega
  have h₃ : a (i-1)≤mult (i-1) x*P := by
    by_contra! h'
    exact Nat.find_min h (show i-1 < i by omega) ⟨by omega,h'⟩
  have h₄ := predecessor_order h₂ (show i≤x by omega)
  have h₅ := increasing.monotone (show t≤x-1 by omega)
  have h₆ : a x-a (x-1)≤P := (show a x-a (x-1)≤a x-a t by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (increasing hz)))
  have h₇ := gap_step (show x-1<x by omega) hi ((Nat.mul_le_mul_left _ h₆).trans_lt hi')
  have h₈ := Nat.mul_le_mul_right P (show mult (i-1) x+2≤mult i x by omega)
  rw [add_mul] at h₈
  exact ⟨i,by omega,h₂,h₃,hi',h₄,h₇,show 2*P<a i-a (i-1) by omega⟩

theorem earlier_rapid (ht : 0<t) (hl : t<x) (hz : 0<z) (hz' : z<y)
    (hxy : x*y≤n) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    ∃ i, i<min x y ∧ FastRise i (max x y) ((a x-a t)*(a y-a z)) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h,mul_comm (a x-a t)]
    rw [mul_comm] at hxy hg
    rw [mul_comm (a x-a t),mul_comm (a x)] at hs
    exact fast_source hz hz' hl (by omega) h hxy hg hs
  rw [max_eq_left h,min_eq_right h]
  exact fast_source ht hl hz' (by omega) h hxy hg hs

theorem FastRise.divisible (h : FastRise i x P) (hd : a x-a (x-1)∣P) :
    let G := a i-a (i-1)
    a i≤(G-2*P)*(G-P) ∧ ∀ q j, q.Prime → q^j∣a i → q^j+P≤G := by
  intro G
  let u := a i-mult i x*P
  let v := a i-mult i (x-1)*P
  obtain ⟨hi,ha,hs,hl,hu,hg⟩ := h
  have h₀ := Nat.mul_le_mul_right P hl
  have h₁ := Nat.mul_le_mul_right P hu
  rw [Nat.succ_mul] at h₀ h₁
  have h₂ : 0<u ∧ u+P≤v ∧ v+P≤G := by unfold u v G;omega
  have h₃ : a i∣mult i x*mult i (x-1)*P := by
    have hh : (a x).gcd (a (x-1))∣P :=
      (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).trans hd
    have h' := Nat.mul_dvd_mul_left (mult i x*mult i (x-1)) hh
    rw [←joint_eq] at h'
    exact (dvd_mul_left ..).trans h'
  have h₄ : a i∣mult i x*P*(mult i (x-1)*P) := by
    rw [←mul_assoc,mul_right_comm (mult i x)]
    exact dvd_mul_of_dvd_left h₃ _
  have h₅ : a i∣u*v := by
    unfold u v
    rw [Nat.sub_mul,Nat.mul_sub (mult i x*_)]
    exact Nat.dvd_sub (dvd_mul_right ..) (Nat.dvd_sub (dvd_mul_left ..) h₄)
  have h₆ : a i≤u*v := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) h₅
  refine ⟨h₆.trans (Nat.mul_le_mul (by omega) (by omega)),?_⟩
  intro q j hq hj
  rcases joint_power_split hq hj x (x-1) with h|h
  · have h₇ := Nat.le_of_dvd (show 0<u by omega)
      (Nat.dvd_sub hj (h.trans (Nat.mul_dvd_mul_left _ hd)))
    omega
  have h₇ := Nat.le_of_dvd (show 0<v by omega)
    (Nat.dvd_sub hj (h.trans (Nat.mul_dvd_mul_left _ hd)))
  omega

theorem rapid_adjacent (hx : 2≤x) (hy : 2≤y)
    (hxy : x*y≤n) (hg : 1<(a x-a (x-1))*(a y-a (y-1)))
    (hs : (a x-a (x-1))*(a y-a (y-1))*a n≤a x*a y) :
    let P := (a x-a (x-1))*(a y-a (y-1))
    ∃ i, i<min x y ∧ FastRise i (max x y) P ∧
      a i≤(a i-a (i-1)-2*P)*(a i-a (i-1)-P) ∧
      ∀ q j, q.Prime → q^j∣a i → q^j+P≤a i-a (i-1) := by
  intro P
  obtain ⟨i,hi,h⟩ := earlier_rapid (by omega) (by omega) (by omega) (by omega) hxy hg hs
  refine ⟨i,hi,h,h.divisible ?_⟩
  rcases le_total x y with h|h
  · rw [max_eq_right h];exact dvd_mul_left ..
  rw [max_eq_left h];exact dvd_mul_right ..

end A211384Global
#print axioms A211384Global.earlier_rapid
#print axioms A211384Global.rapid_adjacent
