import A211384Track22CofaceReflectHalf
import A211384Track22Placement

/-!
# Fitting all proper divisors into the projected comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem reflect_fit (hp : 5≤p) (hq : 5≤q) (hx : 14≤x)
    (ho : ¬2∣p) (hw : ¬2∣q) :
    ∃ u v t, 0<u ∧ 0<v ∧ ¬2∣v ∧ 1<t ∧ t<2*x ∧
      q*x≤2*(u*t) ∧ p*(2*x)≤v*t ∧ u*(v*t)≤p*(q*x) := by
  let t := 2*x-1
  let u := (5*q+18)/19
  have hu' : 5*q≤19*u := by unfold u;omega
  have h₁ : 19*x≤10*t := by unfold t;omega
  have h₂ := Nat.mul_le_mul hu' h₁
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 19] at h₂
  by_cases h : p=5 ∧ q=5
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨2,7,(5*x+2)/3,by decide,by decide,by decide,by omega,by omega,by omega,by omega,by omega⟩
  by_cases h' : p=7 ∧ q=5
  · obtain ⟨rfl,rfl⟩ := h'
    exact ⟨2,9,(5*x+2)/3,by decide,by decide,by decide,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨v,hv,hv',ha,hb⟩ := odd_above (by unfold t;omega : 0<t)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<2*x))
  refine ⟨u,v,t,by omega,hv,hv',by unfold t;omega,by unfold t;omega,by omega,ha,?_⟩
  rw [Nat.mul_left_comm p] at hb
  have ht : t<2*x := by unfold t;omega
  have h₃ := Nat.mul_le_mul_right x hp
  by_cases hq' : q=5
  · subst q
    have hp' := Nat.mul_le_mul_right x (show 9≤p by omega)
    have : u=2 := by unfold u;decide
    rw [this,Nat.mul_left_comm p]
    omega
  have he : 5*(v*t)≤14*(p*x) := by omega
  have hu : 14*u≤5*q := by
    by_cases he : q≥11
    · unfold u;omega
    have : q=7 ∨ q=9 := by omega
    rcases this with rfl|rfl <;> unfold u <;> decide
  have ht := Nat.mul_le_mul hu he
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 5,Nat.mul_left_comm q p] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.reflect_fit
