import Mathlib.Tactic

/-!
# Excluding the exact rational slope

After clearing the slope denominator the constant and linear
coefficients vanish separately modulo the large integer r.
-/

namespace A211384Bridge.Diagonal
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 20000

private theorem coefficient {r x y : ℤ} (hr : 0<r) (he : r*x+y=0) (hy : |y|<r) :
    x=0 ∧ y=0 := by
  have h : |r*x|<r := by rw [show r*x= -y by linarith only [he],abs_neg];exact hy
  rw [abs_mul,abs_of_pos hr] at h
  have h₀ : x=0 := by
    by_contra h₀
    exact h.not_ge (le_mul_of_one_le_right hr.le (by rw [←Int.natCast_natAbs];omega))
  exact ⟨h₀,by rw [h₀,mul_zero,zero_add] at he;exact he⟩

theorem final_absurd {N r s j z d a b : ℤ} (hn : 100≤N) (hr : N^10000≤r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (ha : 0<a) (ha' : a≤N^200) (hb : 0<b) (hb' : b≤N^200)
    (hs : 3*b*s=a*(3*r+j)) :
    let T:=d*(4*r*s+j^2)+z-d*(2*j*s)
    b^3*(T*s*((T+z)*r-z*j)+j^2*z^2) ≠ 16*d^2*a^3*r^6 := by
  intro T he
  let U := d*j^2
  let V := b*z
  let W := (3*b-2*a)*U
  let R := W+3*V
  have hT : 3*b*T=12*a*d*r^2-2*a*d*j*r+R := by
    unfold T R W U V
    linear_combination d*(4*r-2*j)*hs
  have he' : (12*a*d*r^2-2*a*d*j*r+R)*a*(3*r+j)*
      ((12*a*d*r^2-2*a*d*j*r+R+3*V)*r-3*V*j)+27*b*V^2*j^2 = 27*16*d^2*a^3*r^6 := by
    rw [←hT,mul_assoc (3*b*T) a,←hs]
    unfold V
    linear_combination 27*he
  let A := -a*W+3*(3*b-a)*V
  let B := W^2+6*a*U*V-9*V^2
  let P := 81*a*b^2*d*j^2*z+27*a*b^2*d^2*j^4+54*a*b^2*z^2-90*a^2*b*d*j^2*z-
    48*a^2*b*d^2*j^4+20*a^3*d^2*j^4
  let Q := 2*a^2*d*j*(-27*b*z+18*b*d*j^2-10*a*d*j^2)
  let S := 36*a^2*d*(9*b*z+6*b*d*j^2-5*a*d*j^2)
  have h₀ : r*(r*(r*(r*S+Q)+P)+a*j*B)+3*j^2*V*A=0 := by
    unfold A B P Q S R W U V at *
    linear_combination he'
  have h₁ : 0<N := by omega
  have h₂ : 0<r := (pow_pos h₁ _).trans_le hr
  let K := N^200
  change a≤K at ha'
  change b≤K at hb'
  have hk : N≤K := le_self_pow₀ (by omega) (by decide)
  have hk' : 100≤K := by omega
  have hk₁ : 100*K^10<r := calc
    _ ≤ K*K^10 := by gcongr
    _ = N^2200 := by unfold K;rw [←pow_succ',←pow_mul]
    _ < N^10000 := pow_lt_pow_right₀ (by omega) (by decide)
    _ ≤ _ := hr
  have hk₂ : 1≤K := by omega
  have hj₁ := hj'.trans hk
  have hz₁ := hz'.trans hk
  have hd₁ := hd'.trans hk
  have hu : 0<U := by unfold U;positivity
  have hu' : U≤K^3 := by unfold U;rw [pow_succ' K 2];gcongr
  have hv : 0<V := by unfold V;positivity
  have hv' : V≤K^2 := by unfold V;rw [sq];gcongr
  have hW : |W|≤5*K^4 := by
    unfold W
    rw [abs_mul,abs_of_pos hu]
    calc
      _ ≤ (5*K)*K^3 := by
        have : |3*b-2*a|≤5*K := by rw [abs_le];omega
        gcongr
      _ = _ := by ring
  have hA : |A|≤20*K^5 := by
    unfold A
    apply (abs_add_le ..).trans
    rw [abs_mul (-a),abs_neg,abs_mul (3*(3*b-a)),abs_mul (3:ℤ),abs_of_pos ha,
      abs_of_pos hv,abs_of_pos (by decide : 0<(3:ℤ))]
    have h₃ : |3*b-a|≤4*K := by rw [abs_le];omega
    calc
      _ ≤ K*(5*K^4)+3*(4*K)*K^2 := by gcongr
      _ = 5*K^5+12*K^3 := by ring
      _ ≤ _ := by linarith only [pow_le_pow_right₀ hk₂ (by decide : 3≤5),show 0≤K^5 by positivity]
  have hB : |B|≤40*K^8 := by
    unfold B
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),←sq_abs W]
    calc
      _ ≤ (5*K^4)^2+6*K*K^3*K^2+9*(K^2)^2 := by gcongr
      _ = 25*K^8+6*K^6+9*K^4 := by ring
      _ ≤ _ := by linarith only [pow_le_pow_right₀ hk₂ (by decide : 6≤8),
        pow_le_pow_right₀ hk₂ (by decide : 4≤8)]
  obtain ⟨h₃,_⟩ := coefficient h₂ h₀ (by
    have h₅ : |3*j^2*V*A|<r := by
      rw [abs_mul,abs_of_pos (by positivity : 0<3*j^2*V)]
      calc
        _ ≤ 3*K^2*K^2*(20*K^5) := by gcongr
        _ = 60*K^9 := by ring
        _ ≤ 100*K^10 := by gcongr <;> omega
        _ < _ := hk₁
    exact h₅)
  obtain ⟨h₄,_⟩ := coefficient h₂ h₃ (by
    have h₆ : |a*j*B|<r := by
      rw [abs_mul,abs_of_pos (by positivity : 0<a*j)]
      calc
        _ ≤ K*K*(40*K^8) := by gcongr
        _ = 40*K^10 := by ring
        _ ≤ 100*K^10 := by gcongr;decide
        _ < _ := hk₁
    exact h₆)
  have h₅ : |P|<r := by
    unfold P
    have h₅ : 0≤81*a*b^2*d*j^2*z+27*a*b^2*d^2*j^4+54*a*b^2*z^2 := by positivity
    have h₆ : 0≤90*a^2*b*d*j^2*z := by positivity
    have h₇ : 0≤48*a^2*b*d^2*j^4 := by positivity
    have h₈ : 0≤20*a^3*d^2*j^4 := by positivity
    apply lt_of_le_of_lt (abs_add_le ..)
    apply lt_of_le_of_lt (add_le_add_left (abs_sub ..) _)
    apply lt_of_le_of_lt (add_le_add_left (add_le_add_left (abs_sub ..) _) _)
    rw [abs_of_nonneg h₅,abs_of_nonneg h₆,abs_of_nonneg h₇,abs_of_nonneg h₈]
    calc
      _ ≤ 81*K*K^2*K*K^2*K+27*K*K^2*K^2*K^4+54*K*K^2*K^2+90*K^2*K*K*K^2*K+
          48*K^2*K*K^2*K^4+20*K^3*K^2*K^4 := by gcongr
      _ = 171*K^7+95*K^9+54*K^5 := by ring
      _ ≤ 100*K^10 := by
        have h := mul_le_mul_of_nonneg_right hk' (show 0≤K^9 by positivity)
        linarith only [h,pow_le_pow_right₀ hk₂ (by decide : 7≤9),
          pow_le_pow_right₀ hk₂ (by decide : 5≤9),show 0≤K^9 by positivity]
      _ < _ := hk₁
  obtain ⟨h₆,h₇⟩ := coefficient h₂ h₄ h₅
  have h₈ : |Q|<r := by
    unfold Q
    rw [abs_mul,abs_of_pos (by positivity : 0<2*a^2*d*j)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left (abs_add_le ..) _) (by positivity))
    rw [abs_mul ((-27 : ℤ)*b),abs_mul (-27 : ℤ),abs_of_pos (by positivity : 0<18*b*d*j^2),
      abs_of_pos (by positivity : 0<10*a*d*j^2),abs_of_pos hb,abs_of_pos hz,abs_neg,abs_of_pos (by decide : 0<(27:ℤ))]
    calc
      _ ≤ 2*K^2*K*K*((27*K)*K+18*K*K*K^2+10*K*K*K^2) := by gcongr
      _ = 54*K^6+56*K^8 := by ring
      _ ≤ 100*K^10 := by
        have h := mul_le_mul_of_nonneg_right hk' (show 0≤K^8 by positivity)
        linarith only [h,pow_le_pow_right₀ hk₂ (by decide : 6≤8),
          pow_le_pow_right₀ hk₂ (by decide : 9≤10),show 0≤K^8 by positivity]
      _ < _ := hk₁
  obtain ⟨h₉,h₁₀⟩ := coefficient h₂ h₆ h₈
  have h₁₁ := (mul_eq_zero.mp h₉).resolve_left (by positivity)
  have h₁₂ := (mul_eq_zero.mp h₁₀).resolve_left (by positivity)
  have h₁₃ : 15*z=2*d*j^2 := by
    apply mul_left_cancel₀ hb.ne'
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination 2*h₁₁-h₁₂
  have h₁₄ : 25*a=36*b := by
    apply mul_right_cancel₀ (by positivity : d*j^2≠0)
    linear_combination -5*h₁₁+3*b*h₁₃
  have h₁₅ : 0=1249020*b^3*d^2*j^4 := by
    unfold P at h₇
    linear_combination 140625*h₇ -
      (-506250*a*b*d*j^2*z-108000*a*b*d^2*j^4+112500*a^2*d^2*j^4-
        273375*b^2*d*j^2*z-3645*b^2*d^2*j^4+303750*b^2*z^2)*h₁₄ -
      (-558900*b^3*d*j^2+729000*b^3*z)*h₁₃
  exact (by positivity : 0<1249020*b^3*d^2*j^4).ne h₁₅

end A211384Bridge.Diagonal
#print axioms A211384Bridge.Diagonal.final_absurd
