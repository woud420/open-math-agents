import A211384ABCCubicSplit

/-!
# The primitive quadratic and its two cubic factors

Q divides the resultant of Q and the accompanying linear form.
The factorization R(XH+1)=(Ht−H−1)(sHt−R) then splits,
after removing H+1, into two binary cubics.
-/

namespace A211384ABC.DivGap
open CubicSplit
set_option maxHeartbeats 2400000

variable {D s R j u v g H X Y t Q : ℤ}

def quad (D s R j u v : ℤ) := 2*D*s*u^2-2*D*(s+R)*u*v-j*v^2

def lin (D R j u v : ℤ) := -2*D*R*u-(D*R+2*j)*v

def res (D s R j : ℤ) :=
  2*D*s*(D*R+2*j)^2+2*D*(s+R)*(D*R+2*j)*(2*D*R)-j*(2*D*R)^2

def A (D s : ℤ) := -2*D*s
def B (D s R j : ℤ) := D*R+2*D*s-j
def C₃ (D s R j : ℤ) := 4*D*s^2*j+6*D^2*R*s^2+8*D^2*R^2*s
def C₂ (D s R j : ℤ) := 6*D*R*s*j-4*D*s^2*j-6*D^2*R*s^2-6*D^2*R^2*s-4*D^2*R^3
def C₁ (D s R j : ℤ) := -D*R*s*j-4*D*R^2*j+D^2*R^2*s+2*s*j^2
def C₀ (R j : ℤ) := -R*j^2

def F (D s R j u v : ℤ) := cubic (A D s) 0 (B D s R j) j u v
def G (D s R j u v : ℤ) :=
  cubic (C₃ D s R j) (C₂ D s R j) (C₁ D s R j) (C₀ R j) u v

private theorem mod_quad {a b c m n : ℤ}
    (he : Q=a*u^2+b*u*v+c*v^2) (hm : Q∣m*u+n*v)
    (hco : IsCoprime u v) :
    Q∣a*n^2-b*m*n+c*m^2 := by
  obtain ⟨r,hr⟩ := hm
  let Z := a*n^2-b*m*n+c*m^2
  have h₁ : Q ∣ u^2*Z := by
    refine ⟨n^2+r*(c*(m*u-n*v)-b*n*u), ?_⟩
    unfold Z
    linear_combination -n^2*he+(c*(m*u-n*v)-b*n*u)*hr
  have h₂ : Q ∣ v^2*Z := by
    refine ⟨m^2+r*(a*(n*v-m*u)-b*m*v), ?_⟩
    unfold Z
    linear_combination -m^2*he+(a*(n*v-m*u)-b*m*v)*hr
  obtain ⟨x,y,hxy⟩ := (show IsCoprime (u^2) (v^2) from hco.pow)
  change Q∣Z
  convert dvd_add (dvd_mul_of_dvd_right h₁ x) (dvd_mul_of_dvd_right h₂ y) using 1
  linear_combination -Z*hxy

theorem scaled_res {a b c m n : ℤ}
    (he : Q=a*u^2+b*u*v+c*v^2) (hm : g*Q = -m*u-n*v)
    (hco : IsCoprime u v) :
    Q∣a*n^2-b*m*n+c*m^2 :=
  mod_quad he ⟨-g,by linear_combination hm⟩ hco

private theorem factors {b : ℤ}
    (hQ : Q=quad D s R j u v) (he : g*Q=b*lin D R j u v)
    (hb : b≠0) (hu : t=g*u) (hv : b*(H+1)=g*v) :
    F D s R j u v = Q*(H*u-v) ∧
    b*v*G D s R j u v = Q^2*(s*H*t-b*R) := by
  have h₁ : H*Q=lin D R j u v*v-Q := by
    apply mul_left_cancel₀ hb
    linear_combination Q*hv+v*he
  have h₂ : t*Q=b*lin D R j u v*u := by linear_combination Q*hu+u*he
  constructor
  · rw [show Q*(H*u-v)=H*Q*u-Q*v by ring,h₁,hQ]
    unfold F A B cubic quad lin
    ring
  rw [show Q^2*(s*H*t-b*R)=s*(H*Q)*(t*Q)-b*Q^2*R by ring,h₁,h₂,hQ]
  unfold G C₃ C₂ C₁ C₀ cubic quad lin
  ring

theorem first_factor {b : ℤ} (he : g*quad D s R j u v=b*lin D R j u v)
    (hb : b≠0) (hu : t=g*u) (hv : b*(H+1)=g*v) :
    F D s R j u v = quad D s R j u v*(H*u-v) :=
  (factors rfl he hb hu hv).1

theorem product {Z k b : ℤ}
    (hQ : Q=quad D s R j u v) (he : g*Q=b*lin D R j u v)
    (hb : b≠0) (hu : t=g*u) (hv : b*(H+1)=g*v) (hH : H+1≠0)
    (hx : X=Y+1) (her : b*(b*Y+t)*R+s*b*t*(H+1)=s*H*t^2)
    (hz : D*(X*H+1)=(H+1)*k*Z^6) :
    D*(F D s R j u v * G D s R j u v)=R*Q^3*k*Z^6 := by
  obtain ⟨hf,hg⟩ := factors hQ he hb hu hv
  have h₀ : g*(H*u-v)=H*t-b*(H+1) := by linear_combination -H*hu+hv
  have h₁ : b^2*R*(X*H+1)=(H*t-b*(H+1))*(s*H*t-b*R) := by
    linear_combination H*b^2*R*hx+H*her
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hb) hH)
  rw [hf,show b^2*(H+1)*(D*(Q*(H*u-v)*G D s R j u v))=
    D*Q*(g*(H*u-v))*(b*v*G D s R j u v) by
      linear_combination D*Q*(H*u-v)*G D s R j u v*b*hv,h₀,hg]
  linear_combination -D*Q^3*h₁+b^2*R*Q^3*hz

theorem common_dvd (hQ : Q=quad D s R j u v)
    {W : ℤ} (hf : W∣F D s R j u v) (hg : W∣D*G D s R j u v) :
    W ∣ D*Q^2*((R-s)*u+(-s)*v) := by
  have h₀ : Q^2*((R-s)*u-s*v) =
      (s*lin D R j u v*u+s*Q)*F D s R j u v-u*v*G D s R j u v := by
    rw [hQ]
    unfold F G A B C₃ C₂ C₁ C₀ cubic quad lin
    ring
  rw [show D*Q^2*((R-s)*u+(-s)*v)=D*(Q^2*((R-s)*u-s*v)) by ring,h₀,
    mul_sub,←mul_assoc,mul_left_comm D (u*v)]
  exact dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.product
#print axioms A211384ABC.DivGap.common_dvd
