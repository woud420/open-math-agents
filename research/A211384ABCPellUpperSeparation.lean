import A211384ABCPellUpperRank
import A211384ABCPellUpperSlope

/-!
# Separation of two solutions with the same coefficients

After translating x=3m−2, the numbers 3jr and 3jIc are sixth
roots of two sextics with leading coefficient ratio d I⁵.
Their fourth-degree coefficients control determinants of pairs
of solutions. The constant term of the original cubic prevents
a vanishing first determinant.
-/

namespace A211384ABC
open UpperSlope

set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000

private theorem det_ne {x y R T A a b : ℤ}
    (hx : 10*|b|<x) (hy : x<y) (hb : b≠0)
    (hr : R^3=A*x^3+a*x+b) (ht : T^3=A*y^3+a*y+b) :
    y*R≠x*T := by
  have hx₀ : 0<x := by linarith [abs_nonneg b]
  have hy₀ : 0<y := by omega
  intro h
  have h₁ := congrArg (fun n => n^3) h
  rw [mul_pow,mul_pow,hr,ht] at h₁
  have h₂ : a*x*y*(x+y)+b*(x^2+x*y+y^2)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy.ne')
    linear_combination h₁
  have h₃ : a≠0 := by
    intro h₃
    rw [h₃,zero_mul,zero_mul,zero_mul,zero_add] at h₂
    exact (mul_ne_zero hb (by positivity)) h₂
  have h₄ : 1≤|a| := abs_pos.mpr h₃
  have h₅ : x*y*(x+y) ≤ |b| * (x^2+x*y+y^2) := calc
    _ ≤ |a| * (x*y*(x+y)) := le_mul_of_one_le_left (by positivity) h₄
    _ = |a*x*y*(x+y)| := by
      rw [mul_assoc a x, mul_assoc a,abs_mul,abs_of_pos (by positivity : 0<x*y*(x+y))]
    _ = _ := by
      rw [eq_neg_of_add_eq_zero_left h₂,abs_neg,abs_mul,abs_of_pos (by positivity : 0<x^2+x*y+y^2)]
  have h₆ : x^2+x*y+y^2≤3*y^2 := by nlinarith
  have h₇ := mul_lt_mul_of_pos_right hx (show 0<y^2 by positivity)
  nlinarith only [h₅,h₇,mul_le_mul_of_nonneg_left h₆ (abs_nonneg b),
    show 0≤|b| * y^2 by positivity,show 0≤x^2*y by positivity]

private theorem tail_bound {J F U S R x : ℤ} (hx : 1≤x)
    (hj : |J|≤R) (hf : |F|≤R) (hu : |U|≤R) (hs : |S|≤R) :
    |J*x^3+F*x^2+U*x+S| ≤ 4*R*x^3 := by
  have hR : 0≤R := (abs_nonneg _).trans hs
  apply (abs_add_le ..).trans
  refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
  refine le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) ?_
  simp only [abs_mul,abs_pow,abs_of_pos (by omega : 0<x)]
  have h₁ := le_self_pow₀ hx (by decide : 3≠0)
  have h₂ := hs.trans (le_mul_of_one_le_right hR (one_le_pow₀ (n:=3) hx))
  calc
    _ ≤ R*x^3+R*x^3+R*x^3+R*x^3 := by gcongr;norm_num
    _ = _ := by ring

private theorem pair_bounds {x W Z d j I P : ℤ}
    (hp : 100≤P) (hx : 1≤x) (hd : 0<d) (hd' : d≤P)
    (hi : 0<I) (hi' : I≤P) (ha : 0<2*d*j^2) (ha' : 2*d*j^2≤P)
    (h₀ : W^3=2*d*j^2*x^3+u d j*x+v d j)
    (h₁ : d*(9*j^2*I*Z^2)^3=d*(d*I^2)*(2*d*j^2)^2*x^6+
       (x*(x*(x*(x*L₁ d j (d*I^2)+J₁ d j (d*I^2))+F d j (d*I^2))+
        U d j (d*I^2))+S d j (d*I^2)))
    (hu : |u d j|≤P) (hv : |v d j|≤P)
    (hj : |J₁ d j (d*I^2)|≤P) (hf : |F d j (d*I^2)|≤P)
    (hU : |U d j (d*I^2)|≤P) (hS : |S d j (d*I^2)|≤P) :
    let A := 2*d*j^2
    let k := d*I^5
    let B := 2*d*A*u d j
    let C := I^3*L₁ d j (d*I^2)
    let V := 3*j*I*Z
    |d*W^6-d*A^2*x^6-B*x^4|≤P^10*x^3 ∧
    |d*V^6-d*(k*A^2)*x^6-C*x^4|≤P^10*x^3 := by
  intro A k B C V
  have hp₀ : 0<P := by omega
  have h₂ : 4*(2*P^3)≤P^10 := calc
    _ = 8*P^3 := by ring
    _ ≤ P^7*P^3 := by gcongr;linarith only [hp,le_self_pow₀ (by omega : 1≤P) (by decide : 7≠0)]
    _ = _ := by ring
  constructor
  · rw [show d*W^6-d*A^2*x^6-B*x^4 =
        2*d*A*v d j*x^3+d*(u d j)^2*x^2+2*d*u d j*v d j*x+d*(v d j)^2 by
      rw [show W^6=(W^3)^2 by ring,h₀]
      unfold A B
      ring]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤x^3))
    have h₃ : d*P^2 ≤ 2*P^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg P),show 0≤P^3 by positivity]
    apply tail_bound hx
    · rw [abs_mul,abs_of_pos (by unfold A; positivity),show 2*P^3=2*P*P*P by ring]
      unfold A
      gcongr
    · rw [abs_mul,abs_of_pos hd,abs_pow];apply le_trans _ h₃;gcongr
    · simp only [abs_mul,abs_of_pos hd,abs_of_pos (show 0<(2:ℤ) by decide)]
      rw [show 2*P^3=2*P*P*P by ring]
      gcongr
    · rw [abs_mul,abs_of_pos hd,abs_pow];apply le_trans _ h₃;gcongr
  · have h₃ := tail_bound hx hj hf hU hS
    rw [show d*V^6-d*(k*A^2)*x^6-C*x^4=I^3*(J₁ d j (d*I^2)*x^3+
        F d j (d*I^2)*x^2+U d j (d*I^2)*x+S d j (d*I^2)) by
      unfold V C k A
      linear_combination I^3*h₁,abs_mul,abs_pow,abs_of_pos hi]
    calc
      _ ≤ P^3*(4*P*x^3) := by gcongr
      _ = (4*P^4)*x^3 := by ring
      _ ≤ P^6*P^4*x^3 := by
        gcongr
        linarith only [hp,le_self_pow₀ (by omega : 1≤P) (by decide : 6≠0)]
      _ = _ := by ring

theorem slope_separation {N d j I m n r s c f : ℕ}
    (hn : 100≤N) (hN : N^1000000≤m) (hd : 0<d) (hd' : d≤N)
    (hj : 0<j) (hj' : j≤N) (hi : 0<I) (hi' : I≤N)
    (hsq : ∀ t : ℕ, d*I≠t^2) (hne : 6*j≠5*d) (hmn : m<n)
    (he : j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m)
    (hq : d*I*c^6+d*d*(2*m+1)=d*(d*((r^3+m)^2+m^2)+j))
    (he' : j*s^3+4*d*n^2+j=2*d*n^3+(j+d)*n)
    (hq' : d*I*f^6+d*d*(2*n+1)=d*(d*((s^3+n)^2+n^2)+j)) :
    (3*m-2)^11 < (3*n-2)^10 := by
  have hm : 1≤m := (Nat.one_le_pow _ _ (by omega : 0<N)).trans hN
  by_contra! h
  zify [show 2≤3*n by omega, show 2≤3*m by omega] at hn hN hd hd' hj hj' hi hi' hne hmn he hq he' hq' h hm
  let P := (N:ℤ)^20
  let M := P^10
  let x := 3*(m:ℤ)-2
  let y := 3*(n:ℤ)-2
  let A := 2*(d:ℤ)*j^2
  let k := (d:ℤ)*I^5
  let K := (d:ℤ)*I^2
  have h₀ : (N:ℤ)≤P := le_self_pow₀ (by omega) (by decide)
  have hP := hn.trans h₀
  have hP₀ : 0<P := by omega
  have hP' : P≤M := le_self_pow₀ (by omega) (by decide)
  have hx : M^100≤x := by
    unfold M P x
    rw [←pow_mul,←pow_mul]
    exact (pow_le_pow_right₀ (by omega : (1:ℤ)≤N)
      (by decide : 20*(10*100)≤1000000)).trans (by omega)
  have hy : x<y := by unfold x y;omega
  have hx₀ : 10*P<x := calc
    _ < P*P := by gcongr;omega
    _ = P^2 := by ring
    _ ≤ M := pow_le_pow_right₀ (by omega) (by decide)
    _ ≤ M^100 := le_self_pow₀ (by omega) (by decide)
    _ ≤ _ := hx
  have hx₁ : 1≤x := by omega
  have hK : K≤(N:ℤ)^3 := by unfold K;rw [pow_succ' (N:ℤ) 2];gcongr
  have hK₀ : 0<K := by unfold K;positivity
  have hd₀ := hd'.trans h₀
  have hi₀ := hi'.trans h₀
  have ha : 0<A := by unfold A;positivity
  have ha' : A≤P := calc
    _ ≤ (N:ℤ)*N*N^2 := by unfold A;gcongr;omega
    _ = (N:ℤ)^4 := by ring
    _ ≤ P := pow_le_pow_right₀ (by omega) (by decide)
  have ha₁ : A^2≤M := (pow_le_pow_left₀ ha.le ha' _).trans
    (pow_le_pow_right₀ (by omega) (by decide))
  have hk₁ : 0<k := by unfold k;positivity
  have hk₂ : k*A^2≤M := calc
    _ ≤ (P*P^5)*P^2 := by unfold k;gcongr
    _ = P^8 := by ring
    _ ≤ M := pow_le_pow_right₀ (by omega) (by decide)
  obtain ⟨hu,hv,hl,hj₁,_,_,hf,hU,hS,_⟩ := bounds hn hd hd' hj hj' hK₀ hK
  obtain ⟨hW,hZ⟩ := upper_center he hq
  obtain ⟨hW',hZ'⟩ := upper_center he' hq'
  have hb : |2*(d:ℤ)*A*u d j| ≤ M := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*(d:ℤ)*A)]
    calc
      _ ≤ P*P*P*P := by gcongr;omega
      _ = P^4 := by ring
      _ ≤ M := pow_le_pow_right₀ (by omega) (by decide)
  have hc : |(I:ℤ)^3*L₁ d j K|≤M := by
    rw [abs_mul,abs_of_pos (by positivity : 0<(I:ℤ)^3)]
    calc
      _ ≤ P^3*P := by gcongr
      _ = P^4 := by ring
      _ ≤ M := pow_le_pow_right₀ (by omega) (by decide)
  have hc' : (I:ℤ)^3*L₁ d j K≠0 := by
    have : 72*(j:ℤ)-60*d≠0 := by omega
    unfold L₁
    positivity
  have hv' : v d j≠0 := by unfold v;rw [neg_mul];exact neg_ne_zero.mpr (by positivity)
  have hdet := det_ne (by linarith only [hx₀,hv] : 10*|v d j|<x) hy hv' hW hW'
  obtain ⟨h₁,h₂⟩ := pair_bounds hP hx₁ hd hd₀ hi hi₀ ha ha' hW hZ hu hv hj₁ hf hU hS
  obtain ⟨h₃,h₄⟩ := pair_bounds hP (hx₁.trans hy.le) hd hd₀ hi hi₀ ha ha' hW' hZ'
    hu hv hj₁ hf hU hS
  have hs := UpperSlope.rank (hP.trans hP') hx hy.le h hd (hd₀.trans hP')
    (by positivity : 0<A^2) ha₁ hb hk₁ hk₂ hc
    (by positivity) (by positivity) (by positivity) (by positivity)
    h₁ h₃ h₂ h₄ hc' hdet
  have ht : IsSquare ((↑(d*I:ℕ)):ℚ) := by
    obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨z/(I:ℚ)^2,?_⟩
    have hi₁ : 0<I := by omega
    rw [div_pow,eq_div_iff (by positivity),←hz]
    unfold k
    push_cast
    ring
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp (Rat.isSquare_natCast_iff.mp ht)
  exact hsq t ht

end A211384ABC

#print axioms A211384ABC.slope_separation
