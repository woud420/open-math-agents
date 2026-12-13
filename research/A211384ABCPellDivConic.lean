import A211384ABCPellDivForm

/-!
# From a nearby divisor to a binary quadratic equation

For a divisor bY+t of sY(XH+1), write (bY+t)R=st(Ht−b(H+1)).
The modulus H²−1 then gives a conic through the point t=0,H=−1.
Set u/v=t/(b(H+1)) in lowest terms.
-/

namespace A211384ABC.DivGap

set_option maxHeartbeats 2600000
set_option exponentiation.threshold 120000000

theorem conic {H X Y D R s t b : ℤ}
    (hx : X=Y+1) (her : (b*Y+t)*R+s*b*t*(H+1)=s*H*t^2)
    (hd : H^2-1∣D*(H*(X+Y)+1)) :
    ∃ j : ℤ, j*(H^2-1)=D*(2*s*t^2-2*s*b*t+b*R-H*(2*(b*s+R)*t-b*R)) := by
  obtain ⟨w,hw⟩ := hd
  refine ⟨b*R*w-2*D*s*t*(t-b),?_⟩
  linear_combination -b*R*hw + D*H*b*R*hx+2*D*H*her

theorem conic_bound {H W D R s t b j N : ℤ} (hW : |W|=H)
    (hn : 100≤N) (hh : 2≤H)
    (hd : 1≤D) (hd' : D≤N) (hr : 1≤R) (hr' : R≤N^8)
    (hb : 1≤b) (hb' : b≤N)
    (hs : 1≤s) (hs' : s≤N) (ht' : |t|≤N*H)
    (he : j*(W^2-1)=D*(2*s*t^2-2*s*b*t+b*R-W*(2*(b*s+R)*t-b*R))) :
    |j|≤N^12 := by
  have h₀ : b*s≤N^8 := by
    apply (mul_le_mul hb' hs' (by omega) (by omega)).trans
    rw [←sq]
    exact pow_le_pow_right₀ (by omega) (by decide)
  have h₁ : H≤H^2 := le_self_pow₀ (by omega) (by decide)
  have h₂ : 2*D*s*t^2≤2*N^10*H^2 := calc
    _ ≤ 2*N*N*(N*H)^2 := by rw [←sq_abs t];gcongr
    _ = 2*N^4*H^2 := by ring
    _ ≤ _ := by gcongr <;> omega
  have h₃ : D*b*R≤N^10*H^2 := calc
    _ ≤ N*N*N^8 := by gcongr
    _ = N^10 := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by omega)
  have h₄ : D*H*b*R≤N^10*H^2 := calc
    _ ≤ N*H^2*N*N^8 := by gcongr
    _ = _ := by ring
  have h₅ : 2*D*H*(b*s+R)*|t|≤4*N^10*H^2 := calc
    _ ≤ 2*N*H*(N^8+N^8)*(N*H) := by gcongr
    _ = _ := by ring
  have h₆ : 2*D*s*b*|t|≤2*N^10*H^2 := calc
    _ ≤ 2*N*N*N*(N*H) := by gcongr
    _ = 2*N^4*H := by ring
    _ ≤ _ := by gcongr <;> omega
  have h₇ : 12*N^10*H^2≤N^12*(H^2-1) := calc
    _ ≤ 24*N^10*(H^2-1) := by
      linarith only [mul_le_mul_of_nonneg_left (show H^2≤2*(H^2-1) by nlinarith)
        (show 0≤12*N^10 by positivity)]
    _ ≤ N^2*N^10*(H^2-1) := by gcongr <;> nlinarith
    _ = _ := by ring
  rw [show W^2=H^2 by rw [←hW,sq_abs]] at he
  apply le_of_mul_le_mul_right _ (show 0<H^2-1 by nlinarith)
  rw [← abs_of_pos (show 0<H^2-1 by nlinarith),← abs_mul,abs_of_pos (show 0<H^2-1 by nlinarith),
    he,abs_le]
  have h₈ := (abs_le.mp (show |2*D*s*b*t| ≤ 2*N^10*H^2 by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*D*s*b)];exact h₆))
  have h₉ := (abs_le.mp (show |2*D*W*(b*s+R)*t|≤4*N^10*H^2 by
    simp only [abs_mul,abs_of_pos (show 0<(2:ℤ) by decide),abs_of_pos (show 0<D by omega),
      abs_of_pos (show 0<b*s+R by positivity),hW]
    exact h₅))
  have h₁₀ := (abs_le.mp (show |D*W*b*R|≤N^10*H^2 by
    rw [abs_mul,abs_mul,abs_mul,hW,abs_of_pos (show 0<D by omega),
      abs_of_pos (show 0<R by omega),abs_of_pos (show 0<b by omega)]
    exact h₄))
  constructor <;> linarith only [h₂,h₃,h₁₀.1,h₁₀.2,h₈.1,h₈.2,h₉.1,h₉.2,h₇,
    show 0≤D*s*t^2 by positivity,show 0≤D*b*R by positivity]

theorem parametrize {W D R s t b g u v j : ℤ}
    (he : j*(W^2-1)=D*(2*s*t^2-2*s*b*t+b*R-W*(2*(b*s+R)*t-b*R)))
    (hu : t=g*u) (hv : b*(W+1)=g*v) (hg : g≠0) :
    g*quad (b*D) (b*s) R j u v=b*lin (b*D) R j u v := by
  apply mul_left_cancel₀ hg
  rw [hu] at he
  unfold quad lin
  linear_combination -b^2*he+(j*(g*v+b*(W-1))+2*b*D*(b*s+R)*g*u-b^2*D*R)*hv

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.conic
#print axioms A211384ABC.DivGap.parametrize
