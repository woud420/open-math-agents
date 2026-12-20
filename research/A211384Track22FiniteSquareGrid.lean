import A211384Track22FiniteSquareExplicit

/-!
# Prime divisors of the two neighbours with consecutive coefficients

Let p−1=2bt and p+1=2(b+1)z with t=(b+1)k+1 and z=bk+1 prime.
A unit at p² with a(p²)=a(p)^m bounds p in terms of b and m.
This applies when (p+1)/2 is composite.
-/
namespace A211384Rounding

variable {p b k t z m n x y u v r c d e : Nat}

private theorem grid_residue (hu : u<v) (hm : 0<m) (hk : u*x+v=y*e)
    (he : x^m ≡ 1 [MOD e]) : e≤v^m+u^m := by
  have h₁ : ((u:ℤ)*x+v) ≡ 0 [ZMOD (e:ℤ)] := by
    rw [←Int.natCast_mul,←Int.natCast_add,hk]
    exact Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left ..))
  have h₂ := h₁.sub_right v
  rw [Int.add_sub_cancel,Int.zero_sub] at h₂
  have h₃ : (((u:ℤ)*x)^m) ≡ u^m [ZMOD (e:ℤ)] := by
    rw [mul_pow,←Int.natCast_pow,←Int.natCast_pow,←Int.natCast_mul]
    exact Int.natCast_modEq_iff.mpr (by simpa using he.mul_left (u^m))
  have h₄ := Int.modEq_iff_dvd.mp (h₃.symm.trans (h₂.pow m))
  have h₅ : e∣((-(v:ℤ))^m-u^m).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h₄)
  have h₆ := Int.natAbs_sub_le ((-(v:ℤ))^m) (u^m)
  rw [Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,←Int.natCast_pow,Int.natAbs_natCast] at h₆
  have h₇ : 0<((-(v:ℤ))^m-u^m).natAbs := by
    apply Int.natAbs_pos.mpr
    intro h
    have h₈ := congrArg Int.natAbs (show (-(v:ℤ))^m=u^m by omega)
    rw [Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,←Int.natCast_pow,Int.natAbs_natCast] at h₈
    have := Nat.pow_lt_pow_left hu (by omega : m≠0)
    omega
  exact Nat.le_trans (Nat.le_of_dvd h₇ h₅) h₆

private theorem grid_powers (u v : Nat) (hm : 0<m) : u^m+v^m≤(u+v)^m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have hu := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (Nat.le_add_right u v) m)
  have hv := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (Nat.le_add_left v u) m)
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.mul_add]
  exact Nat.add_le_add hu hv

private theorem grid_gap (hc : 2*u<r) (hd : u<d) (ht : y=d*k+1)
    (hz : e=u*k+1) (hx : x=r*y+1) :
    u<r*(d-u)-u ∧ u*x+(r*(d-u)-u)=r*d*e := by
  have h₁ := Nat.le_mul_of_pos_right r (by omega : 0<d-u)
  rw [Nat.mul_sub_left_distrib] at h₁
  refine ⟨by rw [Nat.mul_sub_left_distrib];omega,?_⟩
  rw [hx,ht,hz,Nat.mul_sub_left_distrib,Nat.mul_add,Nat.mul_one,
    Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_add,Nat.mul_one,
    show u*(r*(d*k))=r*d*(u*k) by ac_rfl,Nat.mul_comm u r]
  omega

private theorem grid_bound (hu : 2*u<r) (hd : u<d) (ht : y=d*k+1)
    (hz : e=u*k+1) (hx : x=r*y+1) (hm : 0<m) (he : x^m ≡ 1 [MOD e]) :
    e≤(r*d)^m := by
  obtain ⟨hg,hh⟩ := grid_gap hu hd ht hz hx
  have hv := grid_residue hg hm hh he
  have hw := Nat.le_mul_of_pos_right r (by omega : 0<d-u)
  apply Nat.le_trans hv
  apply Nat.le_trans (grid_powers _ _ hm)
  rw [Nat.sub_add_cancel (by omega : u≤r*(d-u))]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) m

private theorem grid_fits (hb : 1<b) (hk : 96≤k) (ht : t=(b+1)*k+1)
    (hp : p=2*b*t+1) :
    3≤t ∧ 3≤p ∧ k≤p ∧ t≤p ∧ 2*b*((b+1)*k)<p*p ∧ 2*(b*k)<p*p := by
  have h₀ := Nat.le_mul_of_pos_left k (by omega : 0<b)
  have h₁ := Nat.le_mul_of_pos_left t (by omega : 0<2*b)
  have h₂ := Nat.mul_le_mul_left (2*b) (show (b+1)*k≤t by omega)
  have ha := Nat.le_mul_of_pos_left k (by omega : 0<b+1)
  have h₅ := Nat.mul_le_mul_right k (show b≤b+1 by omega)
  have h₃ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₄ := Nat.mul_le_mul_right t (show 2≤2*b by omega)
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem grid_side (hb : 1<b) (hk : 96≤k) (ht : t=(b+1)*k+1)
    (hp : p=2*b*t+1) (ht' : Nat.Prime t) (h : Prior (p*p)) :
    2*Q b k < Q (2*b) t := by
  obtain ⟨ht₀,_,_,_,hn,_⟩ := grid_fits hb hk ht hp
  have he := prime_step (prime_iff.mpr ht') ht₀
  have hu := q_pos (by omega : 0<b) (by omega : 0<k)
  have h₁ : Q b k≤Q b (t-1) := by
    rw [show t-1=(b+1)*k by omega]
    apply h.row (by omega : 0<b) (by omega : 0<b+1) (by omega : 1<k) (by omega)
    rw [Nat.mul_assoc 2] at hn
    omega
  have h₂ : Q b k≤a t := by
    have h₃ := Nat.le_mul_of_pos_right (Q b k) (positive (by omega : 0<k))
    rw [quot] at h₃
    have h₄ := Nat.mul_le_mul_right k (show b≤b+1 by omega)
    exact Nat.le_trans h₃ (term_mono (by omega))
  have h₃ := unit_carry (by omega : 0<b) (by omega) he h₂ h₁
  have h₄ := Nat.le_mul_of_pos_left t (by omega : 0<b)
  have h₅ := Nat.le_mul_of_pos_left k (by omega : 0<b+1)
  have h₆ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₇ := h.pack_thirtySeven (by omega : 96≤b*t)
    (by rw [←Nat.mul_assoc];omega)
  rw [q_mul (by omega : 0<b) (by omega : 0<t)]
  exact Nat.lt_of_lt_of_le (by omega : 2*Q b k<37*Q b k) (Nat.mul_le_mul h₇ h₃)

private theorem grid_cap (hb : 1<b) (hk : 96≤k) (ht : t=(b+1)*k+1)
    (hz : z=b*k+1) (hp : p=2*b*t+1)
    (hp' : Nat.Prime p) (ht' : Nat.Prime t) (hz' : Nat.Prime z)
    (h : Prior (p*p)) (hm : 0<m) (hh : a (p*p)=a (p*p-1)+1)
    (hr : a (p*p)=a p^m) :
    a p≤Q (2*(b+1)) z*(Q (2*b) t*Q (b+1) k)^m := by
  obtain ⟨ht₀,hp₀,_,_,_,_⟩ := grid_fits hb hk ht hp
  have hc := grid_side hb hk ht hp ht' h
  have hd := quotient_spacing (by omega : 0<k) (by omega : 0<b) (by omega : b≤b+1)
  have hx : a p=Q (2*b) t*a t+1 := by
    rw [quot,prime_step (prime_iff.mpr hp') hp₀,show p-1=2*b*t by omega]
  have hy : a t=Q (b+1) k*a k+1 := by
    rw [quot,prime_step (prime_iff.mpr ht') ht₀,show t-1=(b+1)*k by omega]
  have h₀ := Nat.le_mul_of_pos_left k (by omega : 0<b)
  have he : a z=Q b k*a k+1 := by
    rw [quot,prime_step (prime_iff.mpr hz') (by omega),show z-1=b*k by omega]
  have hv : p+1=2*(b+1)*z := by
    rw [hp,ht,hz,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,
      Nat.mul_add 2,Nat.mul_one,show 2*b*((b+1)*k)=2*(b+1)*(b*k) by ac_rfl,Nat.mul_add 2 b,Nat.mul_one]
    omega
  have h₁ : p*p-1=(p-1)*(p+1) := by
    have := lt_index (by omega : 1<p) (by omega : 0<p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul];omega
  have h₂ : z∣p*p-1 := by
    rw [h₁,hv]
    exact Nat.dvd_trans (Nat.dvd_mul_left z _) (Nat.dvd_mul_left ..)
  have h₃ : a p^m ≡ 1 [MOD a z] := by
    rw [←hr,hh]
    have := (Nat.modEq_zero_iff_dvd.mpr (divides h₂)).add_right 1
    rwa [Nat.zero_add] at this
  have h₄ := grid_bound hc (by omega : Q b k<Q (b+1) k) hy he hx hm h₃
  have h₅ := Nat.mul_le_mul_left (Q (2*(b+1)) z) h₄
  rw [quot,←hv] at h₅
  exact Nat.le_trans (term_mono (Nat.le_succ p)) h₅

private theorem grid_quotient (h : Prior (p*p)) (hp : 3≤p) (hi : 1<x)
    (hx : x≤p) (hu : 1<u) (hr : 2*(2*u+1)^r≤p-1) :
    Q u x^r*a p < a (p*p) := by
  have h₁ := Nat.mul_le_mul_right p hr
  rw [Nat.mul_sub_right_distrib,Nat.one_mul,Nat.mul_comm 2,Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul_left ((2*u+1)^r) (by omega : p+x≤2*p)
  have h₃ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₄ := h.tri_shift (u:=2*u+1) (m:=r) (by omega) (by omega) hi
    (by omega : 0<p) (by omega : (2*u+1)^r*(p+x)≤p*p-1) (by omega)
  have h₅ := quotient_spacing (by omega : 0<x) (by omega : 0<u)
    (by omega : u≤2*u+1)
  have h₆ := Nat.mul_le_mul_right (a p) (Nat.pow_le_pow_left (by omega : Q u x≤Q (2*u+1) x) r)
  have := gap (by omega : p*p-1≤p*p)
  omega

theorem prior_grid_explicit (hb : 1<b) (hk : 96≤k) (ht : t=(b+1)*k+1)
    (hz : z=b*k+1) (hp : p=2*b*t+1)
    (hp' : Nat.Prime p) (ht' : Nat.Prime t) (hz' : Nat.Prime z)
    (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1) (hr : a (p*p)=a p^m) :
    p≤2*(4*b+5)^((1+2*m)*(m-1)) := by
  obtain ⟨ht₀,hp₀,hk₀,ht₁,_,_⟩ := grid_fits hb hk ht hp
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have hm : 0<m := by
    have h₁ := above (by omega : 1<p*p)
    by_contra! h₂
    rw [show m=0 by omega,Nat.pow_zero] at hr
    omega
  have h₁ := grid_cap hb hk ht hz hp hp' ht' hz' h hm hh hr
  let c := 2*(b+1)
  let l := max (Q c z) (max (Q (2*b) t) (Q (b+1) k))
  have h₂ : Q c z≤l := le_max_left ..
  have h₃ : Q (2*b) t≤l := Nat.le_trans (le_max_left ..) (le_max_right ..)
  have h₄ : Q (b+1) k≤l := Nat.le_trans (le_max_right ..) (le_max_right ..)
  have h₅ : a p≤l^(1+2*m) := by
    rw [Nat.pow_add,Nat.pow_one,Nat.pow_mul,Nat.pow_two]
    exact Nat.le_trans h₁ (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left (Nat.mul_le_mul h₃ h₄) _))
  let r := (1+2*m)*(m-1)
  have h₆ : a (p*p)≤l^r*a p := by
    rw [hr]
    have hv := Nat.mul_le_mul_right (a p) (Nat.pow_le_pow_left h₅ (m-1))
    rw [←Nat.pow_succ,show (m-1).succ=m by omega,←Nat.pow_mul] at hv
    exact hv
  apply Nat.le_of_not_lt
  intro hs
  have h₇ : 2*(2*c+1)^r≤p-1 := by
    rw [show 2*c+1=4*b+5 by unfold c;omega]
    unfold r
    omega
  have h₈ := Nat.mul_le_mul_right k (by omega : b≤b+1)
  have h₉ := Nat.le_mul_of_pos_left k (by omega : 0<b)
  have aux (u x : Nat) (hi : 1<x) (hx : x≤p) (hu : 1<u) (hv : u≤c)
      (hl : l=Q u x) : False := by
    rw [hl] at h₆
    exact Nat.not_lt_of_le h₆ (grid_quotient h hp₀ hi hx hu
      (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
        (by omega : 2*u+1≤2*c+1) r)) h₇))
  rcases max_choice (Q c z) (max (Q (2*b) t) (Q (b+1) k)) with he|he
  · exact aux c z (by omega) (by omega) (by unfold c;omega) (Nat.le_refl _) he
  rcases max_choice (Q (2*b) t) (Q (b+1) k) with he'|he'
  · exact aux (2*b) t (by omega) ht₁ (by omega) (by unfold c;omega) (he.trans he')
  exact aux (b+1) k (by omega) hk₀ (by omega) (by unfold c;omega) (he.trans he')

end A211384Rounding
#print axioms A211384Rounding.prior_grid_explicit
