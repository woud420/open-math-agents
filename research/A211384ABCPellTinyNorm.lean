import Mathlib.Tactic

/-!
# The small quotient at the half-index

The leading two residual coefficients of a square-root expansion
would force a common rational root of a quadratic and a cubic.
Their resultant never vanishes for d = 1 or 2.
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

private def l (R d a b : T) := 20*R*a+12*a-4*a*d+10*b
private def m (R a b c : T) := -12*R*a*b-12*R*a^2-8*R^2*a^2-8*a*b+4*a*c-4*b^2
private def p (R d a b : T) := 30*R*a+16*a-12*a*d-6*b
private def q (R d a b c : T) :=
  24*R*a*b-36*R*a^2+24*R*a^2*d-32*R^2*a^2+16*a*b+12*a*c+16*a^2*d+18*b^2
private def r (R a b c : T) :=
  -24*R*a*b^2-24*R*a^2*b-24*R*a^2*c-16*R^2*a^2*b-16*a*b^2-16*a^2*c-8*b^3

private def res (l m p q r : T) :=
  let u := 7*(q-m)+(p-l)*l
  let v := 7*r+(p-l)*m
  m*u^2-l*u*v-7*v^2

private def test (R d : T) :=
  let a := α R d
  let b := β R d
  let c := γ R d
  res (l R d a b) (m R a b c) (p R d a b) (q R d a b c) (r R a b c)

end

private theorem test₁ : ∀ R : ZMod 19, test R 1 ≠ 0 := by decide
private theorem test₂ : ∀ R : ZMod 5, test R 2 ≠ 0 := by decide

private theorem test_nonzero {R d : ℤ} (hd : d=1 ∨ d=2) : test R d ≠ 0 := by
  intro h
  rcases hd with rfl|rfl
  · apply test₁ (R:ZMod 19)
    have h' := congrArg (fun n : ℤ => (n:ZMod 19)) h
    simp only [test,res,l,m,p,q,r,α,β,γ,f,g] at h' ⊢
    push_cast at h'
    exact h'
  apply test₂ (R:ZMod 5)
  have h' := congrArg (fun n : ℤ => (n:ZMod 5)) h
  simp only [test,res,l,m,p,q,r,α,β,γ,f,g] at h' ⊢
  push_cast at h'
  exact h'

private theorem common {l m p q r j n : ℤ} (hn : n≠0)
    (h₁ : -7*j^2+l*n*j+m*n^2=0)
    (h₂ : -7*j^3+p*n*j^2+q*n^2*j+r*n^3=0) : res l m p q r=0 := by
  let u := 7*(q-m)+(p-l)*l
  let v := 7*r+(p-l)*m
  have h₃ : u*j+v*n=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    unfold u v
    linear_combination 7*h₂+((p-l)*n-7*j)*h₁
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  change n^2*(m*u^2-l*u*v-7*v^2)=_
  linear_combination u^2*h₁+(7*u*j-7*v*n-l*u*n)*h₃

theorem no_common {R d j n : ℤ} (hd : d=1 ∨ d=2) (hn : n≠0)
    (h₁ : p₃ R (α R d*n) (β R d*n) (γ R d*n-d*j) j=0)
    (h₂ : p₂ R (α R d*n) (β R d*n) (γ R d*n-d*j) j=0) : False := by
  apply test_nonzero (R:=R) hd
  apply common (j:=j) hn
  · unfold l m
    unfold p₃ at h₁
    linear_combination h₁
  unfold p q r
  unfold p₂ at h₂
  linear_combination h₂

end A211384ABC.Tiny

#print axioms A211384ABC.Tiny.no_common
