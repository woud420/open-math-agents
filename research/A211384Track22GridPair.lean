import A211384Track22GridRoom
import A211384Track22InterpExtraUniform

/-!
# Two earlier products in one comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def GridPair (p q d z : Nat) :=
  ∃ u v w, 0<u ∧ 0<v ∧ 1<w ∧ (¬2∣u ∨ ¬2∣v) ∧
    p≤u*w ∧ q≤v*w ∧ w≤d ∧ u*(v*w)<z

theorem Prior.grid_pair (h : Prior n) (hg : GridPair p q d z)
    (hx : 0<x) (hn : z*x<n) :
    a (p*x)*a (q*x)≤a (z*x-1)*a (d*x) := by
  obtain ⟨u,v,w,hu,hv,hw,ho,h₁,h₂,h₃,h₄⟩ := hg
  have hh := Nat.mul_lt_mul_of_pos_right h₄ hx
  have ha := Nat.mul_le_mul_right x h₁
  have hb := Nat.mul_le_mul_right x h₂
  rw [Nat.mul_assoc,Nat.mul_assoc v] at hh
  rw [Nat.mul_assoc] at ha hb
  have hv' := Nat.lt_of_lt_of_le hw (Nat.le_mul_of_pos_right w hx)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb))
    (Nat.le_trans (h.product hu hv hv' ho (by omega))
      (Nat.mul_le_mul (term_mono (by omega)) (term_mono (Nat.mul_le_mul_right _ h₃))))

theorem grid_pair_large (hr : 2≤r) (hs : 11≤s) (ht : 13≤t) (ho : ¬2∣t) :
    GridPair (2*r*s) (2*r*t) (6*r) (r*s*t) := by
  let u := (s+2)/3
  let v := 2*((t+2)/6)+1
  have hu : 0<u ∧ s≤3*u ∧ 5*u<2*s := by unfold u;omega
  have hv : 0<v ∧ ¬2∣v ∧ t≤3*v ∧ 12*v≤5*t := by unfold v;omega
  refine ⟨u,v,6*r,hu.1,hv.1,by omega,.inr hv.2.1,?_,?_,Nat.le_refl _,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left _ hu.2.1)
      (Nat.le_of_eq (by rw [show 6=2*3 by decide]; ac_rfl))
  · exact Nat.le_trans (Nat.mul_le_mul_left _ hv.2.2.1)
      (Nat.le_of_eq (by rw [show 6=2*3 by decide]; ac_rfl))
  have h₁ := Nat.mul_lt_mul_of_lt_of_le hu.2.2 hv.2.2.2 (by omega)
  have h₂ : 6*(u*v)<s*t := by
    rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 2,show 5*12=60 by decide,
      show 2*5=10 by decide] at h₁
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl : u*(v*(6*r))=r*(6*(u*v))))
    (by rw [Nat.mul_assoc r s];exact Nat.mul_lt_mul_of_pos_left h₂ (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.grid_pair
#print axioms A211384Rounding.grid_pair_large
