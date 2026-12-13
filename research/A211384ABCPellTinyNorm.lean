import Mathlib.Tactic

/-!
# Coefficients of the quadratic congruence and the leading residual terms
-/

namespace A211384ABC.Tiny

set_option maxHeartbeats 3000000

section
variable {T : Type*} [CommRing T]

def f (R d : T) := (2*d+1)*R-2*d^2*(d+1)
def g (R d : T) := (2*d+1)*R-2*d^2*(d+2)
def α (R d : T) := (R-d^2)*(R-d*(d+2))
def β (R d : T) := d^2*f R d*(R-d*(d+2))+d*(d+1)*g R d*(R-d^2)
def γ (R d : T) := d^3*(d+1)*f R d*g R d

def p₃ (R a b c j : T) :=
  -7*j^2+(20*R*a+12*a+10*b)*j-12*R*a*b-12*R*a^2-8*R^2*a^2-8*a*b+4*a*c-4*b^2

def p₂ (R a b c j : T) :=
  -7*j^3+(30*R*a+16*a-6*b)*j^2+
    (24*R*a*b-36*R*a^2-32*R^2*a^2+16*a*b+12*a*c+18*b^2)*j-
    24*R*a*b^2-24*R*a^2*b-24*R*a^2*c-16*R^2*a^2*b-16*a*b^2-16*a^2*c-8*b^3

end

end A211384ABC.Tiny
