import A211384Track22LevelInside
import A211384Track22FaceExchange

/-!
# Making every exchange to a larger base strict
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Widest (p q z : Nat) :=
  ∀ i j d, Peak i j d → i*j*d=p*q*z → d≤z

theorem Widest.symm (h : Widest p q z) : Widest q p z := by
  rwa [Widest,Nat.mul_comm q p]

theorem widest_peak (h : ¬Prior n) :
    ∃ p q z, Peak p q z ∧ Widest p q z ∧ p≤q ∧ p*q*z<n := by
  obtain ⟨i,j,d,hi,hj⟩ := peak_exists h
  have hb (x : Nat) (hx : ∃ p q, Peak p q x ∧ p*q*x=i*j*d) : x≤i*j*d := by
    obtain ⟨p,q,hp,he⟩ := hx
    have h₁ := hp.pair.left.large
    have h₂ := hp.pair.right.large
    rw [←he]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  obtain ⟨z,⟨p,q,hp,he⟩,hm⟩ := largest_bounded ⟨d,i,j,hi,rfl⟩ hb
  have ht : Widest p q z := fun u v t hu hv => hm t ⟨u,v,hu,hv.trans he⟩
  rcases Nat.le_total p q with hl|hl
  · exact ⟨p,q,z,hp,ht,hl,by omega⟩
  exact ⟨q,p,z,hp.symm,ht.symm,hl,by rw [Nat.mul_comm q p];omega⟩

theorem Widest.strict (hm : Widest p q (r*x)) (h : Peak p q (r*x))
    (hr : IsPrime r) (hx : 0<x) (ho : p≠2 ∨ r≠2) (hl : r<q) :
    Q p (q*x)<Q p (r*x) := by
  have hh := Nat.mul_lt_mul_of_pos_right hl hx
  have hz := h.base
  have he : p*r*(q*x)=p*q*(r*x) := by ac_rfl
  apply Nat.lt_of_not_ge
  intro hu
  apply Nat.not_le_of_lt hh (hm p r (q*x) ?_ he)
  apply h.alternate ⟨h.pair.left,hr,ho⟩ (by omega) he
  rw [value,value,Nat.mul_left_comm r q]
  exact Nat.mul_le_mul_right _ hu

end A211384Rounding
#print axioms A211384Rounding.Widest.symm
#print axioms A211384Rounding.widest_peak
#print axioms A211384Rounding.Widest.strict
