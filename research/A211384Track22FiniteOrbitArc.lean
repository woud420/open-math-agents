import A211384Track22FiniteOrbitSeam
import A211384Track22OrbitArcLoss
import A211384Track22FiniteOrbitInsetProducts

/-!
# Every bounded complementary factor gives a strict fall for large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_bounded (b : Nat) :
    ∃ w, ∀ p d x, w≤p → Prior (p*p) → IsPrime p → 1<d → 1<x → x≤b →
      d*x=p-1 → a (p*p)=a (p*p-1)+1 → a (p*(p-1))+a p=a (p*p) →
      Q d ((p+1)*x)<Q d (p*x) ∧
      a (p*x)+a (p-1) ≤ Q d ((p+1)*x)*(a ((p+1)*x)-a (p*x)) := by
  obtain ⟨u,hu⟩ := doubling_bound (a (4*b))
  refine ⟨u+16*b+2,?_⟩
  intro p d x hl h hp hd hx hy he hs hw
  have hf := Nat.mul_le_mul_left 16 hy
  have hv : 16≤d := Nat.le_of_mul_le_mul_right (by omega : 16*x≤d*x) (by omega)
  apply h.orbit_arc_loss hp hd hx he hs hw hv
  intro i hi _ hh
  have hm := Nat.le_mul_of_pos_right p (by omega : 0<x)
  have hn := Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have hg := Nat.le_mul_of_pos_right (Q 4 x) (positive (by omega : 0<x))
  rw [quot] at hg
  have := term_mono (Nat.mul_le_mul_left 4 hy)
  apply Nat.le_of_not_lt
  intro hk
  have := hu (p*p) i h (by omega) (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_bounded
