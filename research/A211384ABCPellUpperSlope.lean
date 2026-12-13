import A211384ABCPellUpperTwist

/-!
# A uniform obstruction for the two leading cube classes

For the upper slope j/d, the cube classes of 2d/j and D/I are
independent provided D/I is itself a noncube. This proof is elementary
and allows each of d,j,D,I to grow as far as m^(1/2000).
-/

namespace A211384ABC
open UpperSlope

set_option maxHeartbeats 2400000

theorem upper_center {m r d j D I c : ℤ}
    (he : j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m)
    (hq : d*I*c^6+D*d*(2*m+1)=D*(d*((r^3+m)^2+m^2)+j)) :
    let x:=3*m-2
    let W:=3*j*r
    let k:=D*I^2
    let Z:=9*j^2*I*c^2
    W^3=2*d*j^2*x^3+u d j*x+v d j ∧
    d*Z^3=d*k*(2*d*j^2)^2*x^6+
      (x*(x*(x*(x*L₁ d j k+J₁ d j k)+F d j k)+U d j k)+S d j k) := by
  intro x W k Z
  have hw : W^3=2*d*j^2*x^3+u d j*x+v d j := by
    unfold W x u v
    linear_combination 27*j^2*he
  refine ⟨hw,?_⟩
  have h₁ : d*Z^3=k*(d*(W^3+27*j^3*m)^2+729*j^6*(d*(m^2-2*m-1)+j)) := by
    unfold W Z k
    linear_combination 729*j^6*I^2*hq
  rw [h₁,hw]
  unfold x L₁ J₁ F U S u v first constant
  ring

theorem slope_obstruction {N d j m r D I c : ℕ}
    (hn : 100≤N) (hN : N^2000≤m)
    (hd : 0<d) (hd' : d≤N) (hj : 0<j) (hj' : j≤N)
    (hD : 0<D) (hD' : D≤N) (hI : 0<I) (hI' : I≤N)
    (he : j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m)
    (hq : d*I*c^6+D*d*(2*m+1)=D*(d*((r^3+m)^2+m^2)+j)) :
    let A:=2*d*j^2
    ∀ t : ℕ, A≠t^3 ∧ A*D*I^2≠t^3 ∧ A^2*D*I^2≠t^3 := by
  intro A t
  have hm : 1≤m := (Nat.one_le_pow _ _ (by omega : 0<N)).trans hN
  zify at hn hN hd hd' hj hj' hD hD' hI hI' he hq hm
  obtain ⟨h₀,h₁⟩ := upper_center he hq
  have hk : (D:ℤ)*I^2≤(N:ℤ)^3 := by rw [pow_succ' (N:ℤ) 2];gcongr
  have hx : (N:ℤ)^2000≤3*(m:ℤ)-2 := by omega
  have h := UpperSlope.limit hn hx hd hd' hj hj' (by positivity) hk
    (by positivity) (by positivity) h₀ h₁ t (by positivity)
  unfold A
  rw [mul_assoc (2*d*j^2) D, mul_assoc ((2*d*j^2)^2) D]
  exact_mod_cast h

end A211384ABC

#print axioms A211384ABC.slope_obstruction
