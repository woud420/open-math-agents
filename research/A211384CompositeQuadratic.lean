import A211384CompositeReduced

/-!
# The next quotient in the mixed cofactor descent

Eliminating k between the two expressions for the quotient n
in the previous resultant gives a quadratic in t. The highest
terms admit a polynomial approximation for 112nt.
The residual factors into two low-degree polynomials. Its leading
coefficient cannot vanish because it has no root modulo 13.
-/

namespace A211384Composite.Pell

set_option maxHeartbeats 3500000
variable {Y k c t m n : ℤ}

def residue (c m n : ℤ) : ℤ :=
  n*(8064*c*m*(n^2+64512000*c^2*n-22658678784000*c^4) -
    n*(n^2-386340864*c^2*n+653864730624000*c^4))

def estimate (c m n : ℤ) : ℤ :=
  4032*c*m*n+21504000*c^2*n-n^2

def coefficient (c m n : ℤ) : ℤ :=
  9408*c*m^2+4917248*m*c^2+5152*c*n

theorem quadratic (h₂ : second Y k c t m) (h₃ : third Y k c t m) :
    ∃ n : ℤ, (k-36)*n=7*m^2+336*m*t+40992*m*c+175616*c*t ∧
      (1728*c*(112*n*t)+estimate c m n)*
      (1728*c*(112*n*t)-estimate c m n-1728*c*coefficient c m n) = residue c m n := by
  unfold second at h₂
  unfold third at h₃
  let n := 112*t^2-5152*c*t-28*m*c*k-1148*m*c
  have he : (k-36)*n=7*m^2+336*m*t+40992*m*c+175616*c*t := by
    unfold n
    linear_combination -(m+28*t)*h₂ + 4*m*h₃
  refine ⟨n,he,?_⟩
  have hh : 112*n*t^2 - coefficient c m n*t =
      196*c*m^3+1147776*m^2*c^2+2156*c*m*n+n^2 := by
    unfold coefficient
    calc
      _ = (196*c*m^3+1147776*m^2*c^2+2156*c*m*n+n^2)+
          n*(112*t^2-5152*c*t-28*m*c*k-1148*m*c-n) := by
            linear_combination 28*m*c*he
      _ = _ := by unfold n;ring
  unfold estimate residue
  rw [show (1728*c*(112*n*t)+ (4032*c*m*n+21504000*c^2*n-n^2))*
      (1728*c*(112*n*t)- (4032*c*m*n+21504000*c^2*n-n^2)-1728*c*coefficient c m n)
      = (1728*c)^2*112*n*(112*n*t^2 - coefficient c m n*t) -
        (4032*c*m*n+21504000*c^2*n-n^2)*
          ((4032*c*m*n+21504000*c^2*n-n^2)+1728*c*coefficient c m n) by ring]
  rw [hh]
  unfold coefficient
  ring

end A211384Composite.Pell

#print axioms A211384Composite.Pell.quadratic
