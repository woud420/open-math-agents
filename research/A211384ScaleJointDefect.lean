import A211384ScaleJoint

/-!
# Earlier failure without primality

For a small product DE a(n)≤a(x)a(y), fix D=a(x)−a(t)>0 and E=a(y)−a(z)>1.
Suppose y(x−t)≤x. This holds whenever t=x−1 and y≤x.
At the first row i with D mult i x < a(i), both deficits
u=a(i)−D mult i x, v=a(i)−D mult i t are positive and below the increment.
Every prime power in a(i) divides one of the deficits.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {x y n t i z q j : ℕ}

theorem gap_order (ht : 0<t) (hl : t<x) (hi : 2≤ i) (ho : i*(x-t)≤x) :
    mult (i-1) x<mult i t := by
  have h₀ := increasing.monotone (show (i-1)*x≤ i*t by
    rw [Nat.sub_mul,one_mul]
    rw [Nat.mul_sub] at ho
    omega)
  rw [mult_eq (i-1) x,mult_eq i t] at h₀
  have h₁ := Nat.mul_lt_mul_of_pos_left (increasing hl)
    ((show 0 < i-1 by omega).trans_le (mult_lower (by omega : 0<x) _))
  exact Nat.lt_of_mul_lt_mul_right (h₁.trans_le h₀)

theorem joint_defect_dvd (i x t : ℕ) :
    a i∣(a i-mult i x*(a x-a t))*(a i-mult i t*(a x-a t)) := by
  let D := a x-a t
  have h₀ : a i∣mult i x*mult i t*(a x).gcd (a t) := by
    rw [←joint_eq]; exact dvd_mul_left ..
  have h₁ : (a x).gcd (a t)∣D :=
    Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have h₂ : a i∣mult i x*D*(mult i t*D) := by
    rw [←mul_assoc,mul_right_comm (mult i x)]
    exact dvd_mul_of_dvd_left (h₀.trans (Nat.mul_dvd_mul_left _ h₁)) _
  rw [Nat.sub_mul,Nat.mul_sub (mult i x*_)]
  exact Nat.dvd_sub (dvd_mul_right ..) (Nat.dvd_sub (dvd_mul_left ..) h₂)

theorem joint_power_split (hq : q.Prime) (hj : q^j∣a i) (x t : ℕ) :
    q^j∣mult i x*(a x-a t) ∨ q^j∣mult i t*(a x-a t) := by
  let R := q^j
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left R (a x))
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left R (a t))
  have aux (s : ℕ) : R∣mult i s*(R.gcd (a s)) := by
    rw [←Nat.gcd_mul_left]
    refine Nat.dvd_gcd (dvd_mul_left ..) ?_
    rw [←mult_eq]
    exact hj.trans (term_dvd (dvd_mul_right ..))
  rcases le_total u v with h|h
  · have h₀ : R.gcd (a x)∣R.gcd (a t) := by rw [hu,hv];exact pow_dvd_pow q h
    exact .inl ((aux x).trans (Nat.mul_dvd_mul_left _
      (Nat.dvd_sub (Nat.gcd_dvd_right ..) (h₀.trans (Nat.gcd_dvd_right ..)))))
  have h₀ : R.gcd (a t)∣R.gcd (a x) := by rw [hu,hv];exact pow_dvd_pow q h
  exact .inr ((aux t).trans (Nat.mul_dvd_mul_left _
    (Nat.dvd_sub (h₀.trans (Nat.gcd_dvd_right ..)) (Nat.gcd_dvd_right ..))))

def JointDefect (i x t : ℕ) : Prop :=
  let D := a x-a t
  let u := a i-mult i x*D
  let v := a i-mult i t*D
  let G := a i-a (i-1)
  2 ≤ i ∧ a (i-1)≤mult (i-1) x*D ∧
    0<u ∧ u+D≤v ∧ v+D≤G ∧ a i∣u*v ∧ a i≤(G-2*D)*(G-D) ∧
    ∀ q j, q.Prime → q^j∣a i → q^j+D≤G

theorem joint_first (ht : 0<t) (hl : t<x) (hi : 2≤ i) (ho : i*(x-t)≤x)
    (ha : a (i-1)≤mult (i-1) x*(a x-a t))
    (hs : mult i x*(a x-a t)<a i) :
    JointDefect i x t := by
  let D := a x-a t
  let u := a i-mult i x*D
  let v := a i-mult i t*D
  let G := a i-a (i-1)
  have hd : 0<D := Nat.sub_pos_of_lt (increasing hl)
  have h₀ := Nat.mul_le_mul_right D (gap_order ht hl hi ho)
  have h₁ := Nat.mul_le_mul_right D (gap_step hl (by omega) hs)
  rw [Nat.succ_mul] at h₀ h₁
  have h₂ : 0<u ∧ u+D≤v ∧ v+D≤G := by
    change a (i-1)≤mult (i-1) x*D at ha
    change mult i x*D<a i at hs
    unfold u v G;omega
  have h₃ : a i∣u*v := joint_defect_dvd i x t
  have h₄ : a i≤u*v := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) h₃
  refine ⟨hi,ha,h₂.1,h₂.2.1,h₂.2.2,h₃,h₄.trans (Nat.mul_le_mul
    (show u≤G-2*D by omega) (show v≤G-D by omega)),?_⟩
  intro q j hq hj
  change q^j+D≤G
  rcases joint_power_split hq hj x t with h|h
  · have h₅ := Nat.le_of_dvd (show 0<u by omega) (Nat.dvd_sub hj h)
    omega
  have h₅ := Nat.le_of_dvd (show 0<v by omega) (Nat.dvd_sub hj h)
  omega

theorem prior_fall (ht : 0<t) (hl : t<x) (hz : z<y) (hy : 2≤y)
    (hxy : x*y≤n) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    mult (y-1) x*(a x-a t)<a (y-1) := by
  let D := a x-a t
  let E := a y-a z
  let U := mult y x
  let V := mult (y-1) x
  have hd : 0<D := Nat.sub_pos_of_lt (increasing hl)
  have he : 0<E := Nat.sub_pos_of_lt (increasing hz)
  have hx : 0<x := by omega
  have hu : 2≤U := hy.trans (mult_lower hx _)
  have h₀ : U*(D*E)≤a y := gap_upper ht hl hxy hs
  rw [←mul_assoc] at h₀
  have h₁ : V<U := mult_increasing hx (show y-1<y by omega)
  have h₂ : V*D+D≤U*D := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right D h₁
  have h₃ := increasing.monotone (show z≤y-1 by omega)
  have h₄ : a y≤a (y-1)+E := by unfold E;omega
  change V*D<a (y-1)
  rcases (show 1≤E by omega).eq_or_lt with h|h
  · change 1<D*E at hg
    rw [←h,mul_one] at hg h₀
    omega
  have h₅ := Nat.add_le_mul (hu.trans (Nat.le_mul_of_pos_right U hd)) h
  omega

theorem joint_source (ht : 0<t) (hl : t<x) (hz : z<y) (hy : 2≤y)
    (hxy : x*y≤n) (ho : (y-1)*(x-t)≤x) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    ∃ i, i<y ∧ JointDefect i x t := by
  have h₀ := prior_fall ht hl hz hy hxy hg hs
  have h : ∃ i, 0 < i ∧ mult i x*(a x-a t)<a i := ⟨y-1,by omega,h₀⟩
  let i := Nat.find h
  obtain ⟨hi,hi'⟩ := Nat.find_spec h
  change 0 < i at hi
  change mult i x*(a x-a t)<a i at hi'
  have h₁ : i≤y-1 := Nat.find_min' h ⟨by omega,h₀⟩
  have h₂ : 2 ≤ i := by
    by_contra! hi''
    have h₃ := Nat.mul_pos (hi.trans_le (mult_lower (show 0<x by omega) i))
      (Nat.sub_pos_of_lt (increasing hl))
    have h₄ : a i=1 := by rw [show i=1 by omega];decide
    omega
  have h₃ : a (i-1)≤mult (i-1) x*(a x-a t) := by
    by_contra! h'
    exact Nat.find_min h (show i-1 < i by omega) ⟨by omega,h'⟩
  exact ⟨i,by omega,joint_first ht hl h₂
    ((Nat.mul_le_mul_right _ h₁).trans ho) h₃ hi'⟩

theorem adjacent_source (ht : 0<t) (hl : t<x) (hz : z<y) (hy : 2≤y)
    (hxy : x*y≤n) (ho : y-1≤x) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    ∃ i, i<y ∧ JointDefect i x (x-1) := by
  have h₀ := prior_fall ht hl hz hy hxy hg hs
  have h₁ := increasing.monotone (show t≤x-1 by omega)
  have hx : 0<x := by omega
  have h₂ := (Nat.mul_le_mul_left (mult (y-1) x)
    (show a x-a (x-1)≤a x-a t by omega)).trans_lt h₀
  have h : ∃ i, 0 < i ∧ mult i x*(a x-a (x-1))<a i := ⟨y-1,by omega,h₂⟩
  let i := Nat.find h
  obtain ⟨hi,hi'⟩ := Nat.find_spec h
  change 0 < i at hi
  change mult i x*(a x-a (x-1))<a i at hi'
  have h₃ : i≤y-1 := Nat.find_min' h ⟨by omega,h₂⟩
  have h₄ : 2 ≤ i := by
    by_contra! hi''
    have h₅ := Nat.mul_pos (hi.trans_le (mult_lower hx i))
      (Nat.sub_pos_of_lt (increasing (show x-1<x by omega)))
    have h₆ : a i=1 := by rw [show i=1 by omega];decide
    omega
  have h₅ : a (i-1)≤mult (i-1) x*(a x-a (x-1)) := by
    by_contra! h'
    exact Nat.find_min h (show i-1 < i by omega) ⟨by omega,h'⟩
  exact ⟨i,by omega,joint_first (by omega) (by omega) h₄
    (by rw [show x-(x-1)=1 by omega,mul_one];omega) h₅ hi'⟩

theorem small_product_source (ht : 0<t) (hl : t<x) (hz : 0<z) (hz' : z<y)
    (hxy : x*y≤n) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    ∃ i, i<min x y ∧ JointDefect i (max x y) (max x y-1) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    rw [mul_comm] at hxy hg
    rw [mul_comm (a x-a t),mul_comm (a x)] at hs
    exact adjacent_source hz hz' hl (by omega) hxy (by omega) hg hs
  rw [max_eq_left h,min_eq_right h]
  exact adjacent_source ht hl hz' (by omega) hxy (by omega) hg hs

end A211384Global
#print axioms A211384Global.joint_source
#print axioms A211384Global.small_product_source
