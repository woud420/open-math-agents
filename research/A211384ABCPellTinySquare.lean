import A211384ABCPellTinyNorm

/-!
# Clearing the square-root expansion

Put z=w/D and write j K = a z² + b z + c. A square root of
S²−4zT+4z², with S=2K²+2KR−R and T=2K³−2K²+R, agrees through
its constant term with
  S−2zK−z²+2(R+1)z−jz/a+(3R+2)j/a+bj/a²−5j²/(4a²).
The identity below clears all denominators and records the four
remaining coefficients in descending order.
-/

namespace A211384ABC.Tiny

set_option maxHeartbeats 6000000

def p₁ (R a b c j : ℤ) :=
  2*R*a*b*j^2-8*R*a*b^2*j+22*R*a*j^3-48*R*a^2*b*c-16*R*a^2*b*j+
  32*R*a^2*c*j-44*R*a^2*j^2-24*R*a^3*c-24*R^2*a^2*b*j-24*R^2*a^2*j^2-
  16*R^2*a^3*c+8*R^2*a^3*j+28*a*b*c*j-8*a*b*j^2-16*a*b^2*c-10*a*c*j^2+
  18*a*j^3-32*a^2*b*c+16*a^2*c*j+8*a^2*c^2-16*a^2*j^2+4*b*j^3-5*j^4

def p₀ (R a b c j : ℤ) :=
  -96*R*a*b*j^3+120*R*a*j^4-64*R*a^2*b*c*j+32*R*a^2*b*j^2+80*R*a^2*c*j^2-
  232*R*a^2*j^3-128*R*a^3*c*j-192*R*a^3*c^2+64*R*a^3*j^2-144*R^2*a^2*j^3-
  192*R^2*a^3*c*j+96*R^2*a^3*j^2-64*a*b*j^3+80*a*j^4-64*a^2*b*c^2+
  80*a^2*c^2*j-64*a^2*j^3-128*a^3*c^2+40*b*j^4-16*b^2*j^3-25*j^5

private def approx (R a b j w D x s : ℤ) :=
  4*a^2*(s-2*w*j*D*x-j^2*D^2*w^2+2*(R+1)*j^2*D^3*w)-
    4*a*j^3*D^3*w+4*a*j^3*D^4*(3*R+2)+4*b*j^3*D^4-5*j^4*D^4

private theorem expansion {R a b c j w D x s t : ℤ}
    (hx : x=a*w^2+b*D*w+c*D^2)
    (hs : s=2*x^2+2*j*D^2*x*R-j^2*D^4*R)
    (ht : t=2*x^3-2*j*D^2*x^2+j^3*D^6*R) :
    (4*a^2)^2*(s^2-4*j*D*w*t+4*w^2*j^4*D^6)-(approx R a b j w D x s)^2 =
    j^3*D^5*(16*a^3*p₃ R a b c j*w^3 + 8*a^2*D*p₂ R a b c j*w^2 +
      8*a*D^2*p₁ R a b c j*w + D^3*p₀ R a b c j) := by
  rw [hs,ht,hx]
  unfold p₃ p₂ p₁ p₀ approx
  ring

theorem expansion_square {R a b c j w D K S T U : ℤ}
    (hk : j*D^2*K=a*w^2+b*D*w+c*D^2)
    (hs : S=2*K^2+2*K*R-R) (ht : T=2*K^3-2*K^2+R)
    (hu : U^2=D^2*S^2-4*D*w*T+4*w^2) :
    ∃ W : ℤ,
      (4*a^2*j^2*D^3*U)^2-W^2 =
        j^3*D^5*(16*a^3*p₃ R a b c j*w^3 + 8*a^2*D*p₂ R a b c j*w^2 +
          8*a*D^2*p₁ R a b c j*w + D^3*p₀ R a b c j) := by
  have hs' : j^2*D^4*S=2*(j*D^2*K)^2+2*j*D^2*(j*D^2*K)*R-j^2*D^4*R := by rw [hs]; ring
  have ht' : j^3*D^6*T=2*(j*D^2*K)^3-2*j*D^2*(j*D^2*K)^2+j^3*D^6*R := by rw [ht]; ring
  refine ⟨approx R a b j w D (j*D^2*K) (j^2*D^4*S), ?_⟩
  rw [← expansion hk hs' ht', mul_pow, hu]
  ring

end A211384ABC.Tiny

#print axioms A211384ABC.Tiny.expansion_square
