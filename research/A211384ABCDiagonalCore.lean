import A211384ABCDiagonalCubic

/-!
# The diagonal case with almost squarefree upper-half value

After the common part of E,K,H+1 is removed, a cubic at infinity
determines the ratio s/r. The constant term modulo r gives a second
approximation, forcing the limiting cubic root to be rational.
-/

namespace A211384Bridge.Diagonal
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 50000

private def err (r s j z d D _M : ℤ) : ℤ :=
  (D*j^2*z^2+
    2*D*r*s*z^2+
    D*d^2*j^4*r*s+
    2*D*d*j^2*s^2*z+
    4*D*d^2*j^2*r*s^3+
    8*D*d^2*j^2*r^2*s^2+
    12*D*d*r^2*s^2*z+
    3*D*d*j^2*r*s*z) -
  (D*j*s*z^2+
    D*d*j^3*s*z+
    4*D*d^2*j^3*r*s^2+
    10*D*d*j*r*s^2*z)

private theorem err_bound {r s j z d D M N : ℤ}
    (hn : 100≤N) (hr : N^10000≤r) (hs : 0<s) (hs' : s≤N*r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (hD : 0<D) (hD' : D≤N^4) :
    |err r s j z d D M| ≤ N^17*r^4 := by
  have hN : 0<N := by omega
  have hR : 0<r := lt_of_lt_of_le (by positivity) hr
  unfold err
  apply (abs_sub ..).trans
  rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
  have p0 : D*j^2*z^2 ≤ 1*N^15*r^4 := calc
    _ ≤ (N^4)*N^2*N^2 := by gcongr
    _ = 1*N^8*r^0 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p1 : 2*D*r*s*z^2 ≤ 2*N^15*r^4 := calc
    _ ≤ 2*(N^4)*r*(N*r)*N^2 := by gcongr
    _ = 2*N^7*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p2 : D*d^2*j^4*r*s ≤ 1*N^15*r^4 := calc
    _ ≤ (N^4)*N^2*N^4*r*(N*r) := by gcongr
    _ = 1*N^11*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p3 : 2*D*d*j^2*s^2*z ≤ 2*N^15*r^4 := calc
    _ ≤ 2*(N^4)*N*N^2*(N*r)^2*N := by gcongr
    _ = 2*N^10*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p4 : 4*D*d^2*j^2*r*s^3 ≤ 4*N^15*r^4 := calc
    _ ≤ 4*(N^4)*N^2*N^2*r*(N*r)^3 := by gcongr
    _ = 4*N^11*r^4 := by ring
    _ ≤ _ := by gcongr;omega
  have p5 : 8*D*d^2*j^2*r^2*s^2 ≤ 8*N^15*r^4 := calc
    _ ≤ 8*(N^4)*N^2*N^2*r^2*(N*r)^2 := by gcongr
    _ = 8*N^10*r^4 := by ring
    _ ≤ _ := by gcongr;omega
  have p6 : 12*D*d*r^2*s^2*z ≤ 12*N^15*r^4 := calc
    _ ≤ 12*(N^4)*N*r^2*(N*r)^2*N := by gcongr
    _ = 12*N^8*r^4 := by ring
    _ ≤ _ := by gcongr;omega
  have p7 : 3*D*d*j^2*r*s*z ≤ 3*N^15*r^4 := calc
    _ ≤ 3*(N^4)*N*N^2*r*(N*r)*N := by gcongr
    _ = 3*N^9*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p8 : D*j*s*z^2 ≤ 1*N^15*r^4 := calc
    _ ≤ (N^4)*N*(N*r)*N^2 := by gcongr
    _ = 1*N^8*r^1 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p9 : D*d*j^3*s*z ≤ 1*N^15*r^4 := calc
    _ ≤ (N^4)*N*N^3*(N*r)*N := by gcongr
    _ = 1*N^10*r^1 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p10 : 4*D*d^2*j^3*r*s^2 ≤ 4*N^15*r^4 := calc
    _ ≤ 4*(N^4)*N^2*N^3*r*(N*r)^2 := by gcongr
    _ = 4*N^11*r^3 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p11 : 10*D*d*j*r*s^2*z ≤ 10*N^15*r^4 := calc
    _ ≤ 10*(N^4)*N*N*r*(N*r)^2*N := by gcongr
    _ = 10*N^9*r^3 := by ring
    _ ≤ _ := by gcongr <;> omega
  have h₀ : 49*N^15*r^4≤N^17*r^4 := calc
    _ ≤ N^2*N^15*r^4 := by gcongr;nlinarith only [hn]
    _ = _ := by ring
  linarith only [h₀,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11]

private def tailQ (r s j z d D M : ℤ) : ℤ :=
  (D*j^5*z^3+
    4*D*j^3*r^2*z^3+
    2*D*j^3*r*s*z^3+
    3*M*d^2*j^7*r^2*z+
    4*D*d*j^5*r^2*z^2+
    D*d^2*j^7*r*s*z+
    2*D*d*j^4*r*s^2*z^2+
    3*D*d*j^5*r*s*z^2+
    4*D*d^2*j^6*r*s^2*z) -
  (D*j^4*r*z^3+
    D*j^4*s*z^3+
    4*D*j^2*r^3*z^3+
    D*d*j^6*r*z^2+
    D*d*j^6*s*z^2+
    D*d*j^5*s^2*z^2+
    2*D*d^2*j^7*s^2*z+
    4*D*d*j^4*r^3*z^2+
    8*M*d^2*j^6*r^3*z)

private theorem tailQ_bound {r s j z d D M N : ℤ}
    (hn : 100≤N) (hr : N^10000≤r) (hs : 0<s) (hs' : s≤N*r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (hD : 0<D) (hD' : D≤N^4) (hm : 0<M) (hm' : M≤N) :
    |tailQ r s j z d D M| ≤ N^19*r^3 := by
  have hN : 0<N := by omega
  have hR : 0<r := lt_of_lt_of_le (by positivity) hr
  unfold tailQ
  apply (abs_sub ..).trans
  rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
  have p0 : D*j^5*z^3 ≤ 1*N^17*r^3 := calc
    _ ≤ (N^4)*N^5*N^3 := by gcongr
    _ = 1*N^12*r^0 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p1 : 4*D*j^3*r^2*z^3 ≤ 4*N^17*r^3 := calc
    _ ≤ 4*(N^4)*N^3*r^2*N^3 := by gcongr
    _ = 4*N^10*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p2 : 2*D*j^3*r*s*z^3 ≤ 2*N^17*r^3 := calc
    _ ≤ 2*(N^4)*N^3*r*(N*r)*N^3 := by gcongr
    _ = 2*N^11*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p3 : 3*M*d^2*j^7*r^2*z ≤ 3*N^17*r^3 := calc
    _ ≤ 3*N*N^2*N^7*r^2*N := by gcongr
    _ = 3*N^11*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p4 : 4*D*d*j^5*r^2*z^2 ≤ 4*N^17*r^3 := calc
    _ ≤ 4*(N^4)*N*N^5*r^2*N^2 := by gcongr
    _ = 4*N^12*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p5 : D*d^2*j^7*r*s*z ≤ 1*N^17*r^3 := calc
    _ ≤ (N^4)*N^2*N^7*r*(N*r)*N := by gcongr
    _ = 1*N^15*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p6 : 2*D*d*j^4*r*s^2*z^2 ≤ 2*N^17*r^3 := calc
    _ ≤ 2*(N^4)*N*N^4*r*(N*r)^2*N^2 := by gcongr
    _ = 2*N^13*r^3 := by ring
    _ ≤ _ := by gcongr;omega
  have p7 : 3*D*d*j^5*r*s*z^2 ≤ 3*N^17*r^3 := calc
    _ ≤ 3*(N^4)*N*N^5*r*(N*r)*N^2 := by gcongr
    _ = 3*N^13*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p8 : 4*D*d^2*j^6*r*s^2*z ≤ 4*N^17*r^3 := calc
    _ ≤ 4*(N^4)*N^2*N^6*r*(N*r)^2*N := by gcongr
    _ = 4*N^15*r^3 := by ring
    _ ≤ _ := by gcongr;omega
  have p9 : D*j^4*r*z^3 ≤ 1*N^17*r^3 := calc
    _ ≤ (N^4)*N^4*r*N^3 := by gcongr
    _ = 1*N^11*r^1 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p10 : D*j^4*s*z^3 ≤ 1*N^17*r^3 := calc
    _ ≤ (N^4)*N^4*(N*r)*N^3 := by gcongr
    _ = 1*N^12*r^1 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p11 : 4*D*j^2*r^3*z^3 ≤ 4*N^17*r^3 := calc
    _ ≤ 4*(N^4)*N^2*r^3*N^3 := by gcongr
    _ = 4*N^9*r^3 := by ring
    _ ≤ _ := by gcongr;omega
  have p12 : D*d*j^6*r*z^2 ≤ 1*N^17*r^3 := calc
    _ ≤ (N^4)*N*N^6*r*N^2 := by gcongr
    _ = 1*N^13*r^1 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p13 : D*d*j^6*s*z^2 ≤ 1*N^17*r^3 := calc
    _ ≤ (N^4)*N*N^6*(N*r)*N^2 := by gcongr
    _ = 1*N^14*r^1 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p14 : D*d*j^5*s^2*z^2 ≤ 1*N^17*r^3 := calc
    _ ≤ (N^4)*N*N^5*(N*r)^2*N^2 := by gcongr
    _ = 1*N^14*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p15 : 2*D*d^2*j^7*s^2*z ≤ 2*N^17*r^3 := calc
    _ ≤ 2*(N^4)*N^2*N^7*(N*r)^2*N := by gcongr
    _ = 2*N^16*r^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have p16 : 4*D*d*j^4*r^3*z^2 ≤ 4*N^17*r^3 := calc
    _ ≤ 4*(N^4)*N*N^4*r^3*N^2 := by gcongr
    _ = 4*N^11*r^3 := by ring
    _ ≤ _ := by gcongr;omega
  have p17 : 8*M*d^2*j^6*r^3*z ≤ 8*N^17*r^3 := calc
    _ ≤ 8*N*N^2*N^6*r^3*N := by gcongr
    _ = 8*N^10*r^3 := by ring
    _ ≤ _ := by gcongr;omega
  have h₀ : 47*N^17*r^3≤N^19*r^3 := calc
    _ ≤ N^2*N^17*r^3 := by gcongr;nlinarith only [hn]
    _ = _ := by ring
  linarith only [h₀,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17]

private def poly (r s j z d D M : ℤ) : ℤ :=
  let T := d*(4*r*s+j^2)+z-d*(2*j*s)
  D*(T*s*((T+z)*r-z*j)+j^2*z^2)-16*M*d^2*r^6

private theorem coefficients {r s j z d D M N : ℤ}
    (hn : 100≤N) (hr : N^10000≤r) (hs : 0<s) (hs' : s≤N*r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (hD : 0<D) (hD' : D≤N^4) (hm : 0<M) (hm' : M≤N)
    (hf : poly r s j z d D M=0) :
    ∃ a b : ℤ, 0<a ∧ 0<b ∧ a≤N^200 ∧ b≤N^200 ∧ D*a^3=M*b^3 ∧
      |D*s^3-M*r^3|≤N^20*r^2 := by
  have hn₀ : 0<N := by omega
  have hr₀ : 0<r := lt_of_lt_of_le (by positivity) hr
  have hnr : N≤r := (le_self_pow₀ (by omega) (by decide : 10000≠0)).trans hr
  have he := err_bound (M:=M) hn hr hs hs' hj hj' hz hz' hd hd' hD hD'
  have hq := tailQ_bound hn hr hs hs' hj hj' hz hz' hd hd' hD hD' hm hm'
  have h₁ : |D*s^3-M*r^3|≤N^20*r^2 := by
    have hi : 16*d^2*r^3*(D*s^3-M*r^3)=16*j*d^2*D*r^2*s^3-err r s j z d D M := by
      unfold poly at hf
      unfold err
      linear_combination hf
    apply le_of_mul_le_mul_left _ (show 0<16*d^2*r^3 by positivity)
    rw [←abs_of_pos (by positivity : 0<16*d^2*r^3),←abs_mul,hi,abs_of_pos (by positivity : 0<16*d^2*r^3)]
    apply (abs_sub ..).trans
    rw [abs_of_pos (by positivity)]
    have h₀ : 17≤N^2 := by nlinarith only [hn]
    have h₂ : N^10≤N^17 := pow_le_pow_right₀ (by omega) (by decide)
    have h₃ : N^19≤N^20 := pow_le_pow_right₀ (by omega) (by decide)
    calc
      _ ≤ 16*N*N^2*N^4*r^2*(N*r)^3+N^17*r^4 := by gcongr
      _ = 16*N^10*r^5+N^17*r^4 := by ring
      _ ≤ 16*N^17*r^5+N^17*r^5 := by gcongr;omega
      _ = 17*N^17*r^5 := by ring
      _ ≤ N^2*N^17*r^5 := by gcongr
      _ = N^19*r^5 := by ring
      _ ≤ 16*d^2*(N^20*r^5) := (show N^19*r^5≤N^20*r^5 by gcongr).trans
          (le_mul_of_one_le_left (by positivity) (by nlinarith only [show 1≤d by omega]))
      _ = _ := by ring
  let B := D*j*z*(2*d^2*j^4+3*d*j^2*z)
  let C := D*j*z*(d^2*j^4+z^2)
  have hb : 0<B := by unfold B;positivity
  have hc : 0<C := by unfold C;positivity
  have h₃ : 5*N^12≤N^20 := calc
    _ ≤ N*N^12 := by gcongr;omega
    _ = N^13 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  have hb' : B≤N^20 := calc
    _ ≤ N^4*N*N*(2*N^2*N^4+3*N*N^2*N) := by unfold B;gcongr
    _ = 2*N^12+3*N^10 := by ring
    _ ≤ 2*N^12+3*N^12 := by gcongr;omega
    _ = 5*N^12 := by ring
    _ ≤ _ := h₃
  have hc' : C≤N^20 := calc
    _ ≤ N^4*N*N*(N^2*N^4+N^2) := by unfold C;gcongr
    _ = N^12+N^8 := by ring
    _ ≤ N^12+N^12 := by gcongr;omega
    _ ≤ _ := by omega
  have hg : r ∣ D*j*z*(d*j^2*s-2*d*j*s^2-j*z+s*z) := by
    refine ⟨-(D*(-d^2*j^4*s+4*d^2*j^3*s^2-8*d^2*j^2*r*s^2-4*d^2*j^2*s^3+
      16*d^2*j*r*s^3-16*d^2*r^2*s^3-3*d*j^2*s*z+10*d*j*s^2*z-12*d*r*s^2*z-2*s*z^2)+
      16*M*d^2*r^5), ?_⟩
    unfold poly at hf
    linear_combination -hf
  obtain ⟨w,hw⟩ := hg
  let y := (d*j^2+2*d*j*s+z)*w + M*d^2*j^3*z*(3*j^2+4*j*r+4*r^2)
  have h₂ : |y*r^2-C*s*r-B*s^2|≤N^20*r := by
    have heq : (2*r-j)^2*(y*r^2-C*s*r-B*s^2)=tailQ r s j z d D M := by
      unfold tailQ y C B
      unfold poly at hf
      linear_combination -j^3*z*hf-r*(2*r-j)^2*(d*j^2+2*d*j*s+z)*hw
    have h₀ : 0<2*r-j := by omega
    apply le_of_mul_le_mul_left _ (show 0<(2*r-j)^2 by positivity)
    rw [←abs_of_nonneg (sq_nonneg (2*r-j)),←abs_mul,heq,abs_of_nonneg (sq_nonneg (2*r-j))]
    apply hq.trans
    calc
      _ = r^2*(N^19*r) := by ring
      _ ≤ _ := by gcongr <;> omega
  have hN := le_self_pow₀ (show 1≤N by omega) (by decide : 20≠0)
  obtain ⟨a,b,ha,hb,ha',hb',heq⟩ := cubic (N:=N^20) (hn.trans hN) (by rw [←pow_mul];exact hr)
    hs (hs'.trans (mul_le_mul_of_nonneg_right hN hr₀.le)) hm (hm'.trans hN) hD (hD'.trans (pow_le_pow_right₀ (by omega) (by decide)))
    hb hb' hc hc' h₁ h₂
  rw [←pow_mul] at ha' hb'
  exact ⟨a,b,ha,hb,ha',hb',heq,h₁⟩


private theorem exact_ratio {r s j z d D M N a b : ℤ}
    (hn : 100≤N) (hr : N^10000≤r)
    (hj : 0<j) (hj' : j≤N) (hd : 0<d) (hd' : d≤N)
    (hD : 0<D) (hm : 0<M) (hm' : M≤N)
    (hs : 0<s) (ha : 0<a) (hb : 0<b) (hb' : b≤N^200)
    (hab : D*a^3=M*b^3) (hf : poly r s j z d D M=0)
    (he : |err r s j z d D M| ≤ N^17*r^4)
    (h₁ : |D*s^3-M*r^3|≤N^20*r^2) : 3*b*s=a*(3*r+j) := by
  have hn₀ : 0<N := by omega
  have hr₀ : 0<r := lt_of_lt_of_le (by positivity) hr
  have hnr : N≤r := (le_self_pow₀ (by omega) (by decide : 10000≠0)).trans hr
  let u := 3*b*s
  let v := a*(3*r+j)
  have hi : 16*d^2*r^3*D*(u^3-v^3) =
      b^3*((432*j*d^2*r^2*(D*s^3-M*r^3)-27*err r s j z d D M)-
        16*d^2*M*r^3*(9*r*j^2+j^3)) := by
    unfold poly at hf
    unfold err u v
    linear_combination 27*b^3*hf-16*d^2*r^3*(3*r+j)^3*hab
  have h₂ : |16*d^2*r^3*D*(u^3-v^3)| < r^5 := by
    rw [hi,abs_mul,abs_of_pos (by positivity : 0<b^3)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left (abs_sub ..) _) (by positivity))
    rw [abs_mul (432*j*d^2*r^2),abs_mul (27:ℤ),abs_of_pos (by positivity : 0<432*j*d^2*r^2),
      abs_of_pos (by decide : (0:ℤ)<27),abs_of_pos (by positivity : 0<16*d^2*M*r^3*(9*r*j^2+j^3))]
    have h₃ : 9*r*j^2+j^3≤10*r*N^2 := calc
      _ ≤ 9*r*N^2+N^3 := by gcongr
      _ = 9*r*N^2+N*N^2 := by ring
      _ ≤ 9*r*N^2+r*N^2 := by gcongr
      _ = _ := by ring
    calc
      _ ≤ (N^200)^3*(432*N*N^2*r^2*(N^20*r^2)+27*(N^17*r^4)+16*N^2*N*r^3*(10*r*N^2)) := by
        gcongr
      _ = (432*N^623+27*N^617+160*N^605)*r^4 := by ring
      _ ≤ (432*N^623+27*N^623+160*N^623)*r^4 := by gcongr <;> omega
      _ = 619*N^623*r^4 := by ring
      _ < N^2*N^623*r^4 := by gcongr;nlinarith only [hn]
      _ = N^625*r^4 := by ring
      _ ≤ r*r^4 := by gcongr;exact (pow_le_pow_right₀ (by omega) (by decide : 625≤10000)).trans hr
      _ = r^5 := by ring
  change u=v
  by_contra h
  have hv : r≤v := by
    unfold v
    exact (show r≤3*r+j by omega).trans (le_mul_of_one_le_left (by positivity) (by omega))
  have hu : 0<u := by unfold u;positivity
  have hv₀ : 0<v := by omega
  have h₄ : 1≤|u-v| := by rw [le_abs];omega
  have h₅ : r^2≤u^2+u*v+v^2 := by
    apply (show r^2≤v^2 by gcongr).trans
    exact le_add_of_nonneg_left (by positivity)
  apply h₂.not_ge
  rw [show u^3-v^3=(u-v)*(u^2+u*v+v^2) by ring,abs_mul,abs_mul (u-v),
    abs_of_pos (by positivity : 0<u^2+u*v+v^2),abs_of_pos (by positivity : 0<16*d^2*r^3*D)]
  have hd₀ : 1≤d^2 := one_le_pow₀ (by omega)
  calc
    _ = 1*1*r^3*1*(1*r^2) := by ring
    _ ≤ _ := by gcongr <;> omega

theorem rational_solution {r s j z d D M N : ℤ}
    (hn : 100≤N) (hr : N^10000≤r) (hs : 0<s) (hs' : s≤N*r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (hD : 0<D) (hD' : D≤N^4) (hm : 0<M) (hm' : M≤N)
    (hf : let T := d*(4*r*s+j^2)+z-d*(2*j*s)
          D*(T*s*((T+z)*r-z*j)+j^2*z^2)=16*M*d^2*r^6) :
    ∃ a b : ℤ, 0<a ∧ 0<b ∧ a≤N^200 ∧ b≤N^200 ∧ D*a^3=M*b^3 ∧ 3*b*s=a*(3*r+j) := by
  have h₀ : poly r s j z d D M=0 := sub_eq_zero.mpr hf
  obtain ⟨a,b,ha,hb,ha',hb',hab,h₁⟩ :=
    coefficients hn hr hs hs' hj hj' hz hz' hd hd' hD hD' hm hm' h₀
  exact ⟨a,b,ha,hb,ha',hb',hab,exact_ratio hn hr hj hj' hd hd' hD hm hm' hs ha hb hb' hab h₀
    (err_bound hn hr hs hs' hj hj' hz hz' hd hd' hD hD') h₁⟩

end A211384Bridge.Diagonal

#print axioms A211384Bridge.Diagonal.rational_solution
