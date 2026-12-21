import A211384Track22OrbitBowSquare

/-!
# Normalize the remainder at both neighboring terms without any bound on the upper term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitBowCount (p : Nat) := Q (p-1) (p+1)/a p

def orbitBowRest (p : Nat) :=
  Q p p-Q (p-1) (p+1)-orbitBowCount p*(a (p+1)-a p)

theorem orbit_bow_double (hp : IsPrime p) (hj : 2 ≤ j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1)
    (ht : (orbitBowRest p*Q 2 j+orbitBowRest p-1)*(Q 2 j*modulus (j+1)-1)+1 < a (j+1)) :
    Q 2 j=Q 2 (j+1) ∧ a (p+1)-a p+1=Q 2 j*(a (j+1)-a j) ∧
      ∃ T r, 0 < r ∧ r < a (j+1) ∧ orbitBowCount p < T ∧
        Q p p=a (p-1)*T+1 ∧ a j*T=orbitBowCount p*a (j+1)+r ∧
        (T-orbitBowCount p)*a (j+1)=(a (j+1)-a j)*T+r ∧
        r*(a (p+1)-a p)=orbitBowRest p*a j+(orbitBowRest p-1)*(a (j+1)-a j) := by
  obtain ⟨T,H,m,ht₀,hh,hy,hm,hx,hl,hu,hv,hw,_⟩ := orbit_bow_square hp hj he hs
  have hr : orbitBowRest p=H := by unfold orbitBowRest orbitBowCount;omega
  rw [hr] at ht ⊢
  obtain ⟨h₀,h₁,r,hr₀,h₂,h₃⟩ := orbit_bow_index hp hj he hm hh hw ht
  have h₄ := increases j
  have h₅ := increases p
  have h₆ : a p=Q 2 j*a j+1 := by
    rw [quot,prime_step hp (by omega),show p-1=2*j by omega]
  have h₇ : a (p+1)=Q 2 j*a (j+1) := by rw [h₀,quot,show 2*(j+1)=p+1 by omega]
  obtain ⟨h₈,h₉,h₁₀,h₁₁⟩ := orbit_bow_carry ht₀ (q_pos (by decide) (by omega)) h₄
    (by omega : a (j+1)=a j+(a (j+1)-a j)) h₆ h₇ hl hu hv hh h₂ hx hy
  rw [quot,show 2*j=p-1 by omega] at hl
  exact ⟨h₀,by omega,T,r,hr₀,h₉,h₁₁,hl,h₈,h₁₀,h₃⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_double
