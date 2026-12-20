import A211384Track22FiniteSevenOddUpper

/-!
# All costs except five primes in a short initial interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def SevenCluster (d : Nat) :=
  ∃ p r s t u v w x, IsPrime p ∧ IsPrime r ∧ IsPrime s ∧ IsPrime t ∧
    IsPrime u ∧ IsPrime v ∧ IsPrime w ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ u<v ∧ v<w ∧
    0<x ∧ d=p*(r*(s*(t*(u*(v*(w*x)))))) ∧
    SevenCover p r s t u v w (r*(s*(t*(u*(v*(w*x)))))) ∧
    5≤p ∧ u≤p*p ∧ ¬2∣d ∧ ¬3∣d

theorem Prior.seven_exact_upper (h : Prior n) (hd : 2869≤d) (hn : d≤n)
    (hs : SevenFactors d) (ho : ¬EightFactors d) (hc : ¬SevenCluster d) :
    RootCharge d ∧ 8*d*modulus d≤a (d-1)^3 := by
  by_cases he : 2∣d
  · have hh := h.seven_even_exact hd hn he hs ho
    have hi := term_mono (Nat.le_sqrt.mpr (by omega : 8*8≤d))
    have := above (by decide : 1<8)
    refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) hh,?_⟩
    rw [Nat.mul_comm 8]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) hh
  obtain ⟨p,r,s,t,u,v,w,x,fp,fr,fs,ft,fu,fv,fw,hr,hs',ht,hu,hv,hw,hx,hh,hc',_⟩ :=
    hs.exact (by omega) ho
  have hp := fp.large
  have hp' : p≠2 := by intro h₂;apply he;rw [hh,h₂];exact Nat.dvd_mul_right ..
  apply h.seven_odd_upper fp fr fs ft (by omega) hr hs' ht hu hv hw hx _ hc' hh hn
  by_contra h₁
  have hr' := lane_small_prime fr (by omega)
  have hs'' := lane_small_prime fs (by omega)
  have ht' := lane_small_prime ft (by omega)
  have h₃ : p≠3 := by intro h';subst p;omega
  have hl := lane_small_prime fp (by omega)
  apply hc
  refine ⟨p,r,s,t,u,v,w,x,fp,fr,fs,ft,fu,fv,fw,hr,hs',ht,hu,hv,hw,hx,hh,hc',
    by omega,by omega,he,?_⟩
  intro he'
  rw [hh] at he'
  have h₄ := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp he'
  rcases h₄ with h₄|h₄
  · have := fp.factors 3 h₄
    omega
  have := hc' 3 threePrime (by omega) h₄
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.seven_exact_upper
