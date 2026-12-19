import A211384Track22FixAllSquare

/-!
# Choosing two odd multipliers between nearby prime ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_close_place (hp : 17≤p) (ho : ¬2∣p)
    (hq : p<q) (hl : 2*q+3≤r) (hk : r≤3*q) :
    ∃ i j u v, 0<i ∧ 0<j ∧ ¬2∣i ∧ ¬2∣j ∧ 1<u ∧ 1<v ∧
      u≤2*q ∧ v≤2*q ∧ r≤2*u ∧ r≤2*v ∧ p*q≤i*u ∧ 2*(i*u)≤j*v ∧ j*v≤p*r := by
  let i := 2*((p+3)/4)+1
  let j := p+2
  have hi : 0<i ∧ ¬2∣i ∧ p+3≤2*i ∧ 2*i≤p+5 := by unfold i;omega
  have hj : 0<j ∧ ¬2∣j := by unfold j;omega
  have hi' : 3*i≤2*p ∧ j≤2*i ∧ 2*i+j≤3*p := by unfold j;omega
  obtain ⟨s,hs,h₁,h₂⟩ := ceil_mul hi.1 (Nat.mul_pos
    (by omega : 0<p) (by omega : 0<q))
  rw [Nat.mul_comm s] at h₁ h₂
  let u := max s ((r+1)/2)
  have hu : 0<u ∧ r≤2*u ∧ s≤u ∧ (u=s ∨ 2*u≤r+1) := by unfold u;omega
  have h₃ := Nat.mul_le_mul_right q hi'.1
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₃
  have h₄ : 2*(i*u)≤2*(p*q)+2*i := by
    rcases hu.2.2.2 with he|he
    · rw [he];omega
    have hh := Nat.mul_le_mul_left i (show 2*u≤3*q+1 by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm i 2,Nat.mul_left_comm i 3] at hh
    omega
  obtain ⟨v,hv,h₅,h₆⟩ := ceil_mul hj.1 (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hi.1 hu.1))
  rw [Nat.mul_comm v] at h₅ h₆
  have h₇ := Nat.mul_le_mul_right u hi'.2.1
  rw [Nat.mul_assoc] at h₇
  have h₈ : u≤v := Nat.le_of_mul_le_mul_left (by omega : j*u≤j*v) hj.1
  have h₉ := Nat.mul_le_mul_left p hl
  rw [Nat.mul_add,Nat.mul_left_comm p 2,Nat.mul_comm p 3] at h₉
  have h₀ : j*(2*q)=2*(p*q)+4*q := by
    unfold j
    rw [Nat.add_mul,Nat.mul_left_comm p 2]
    omega
  have hw : v≤2*q := Nat.le_of_mul_le_mul_left (by omega : j*v≤j*(2*q)) hj.1
  exact ⟨i,j,u,v,hi.1,hj.1,hi.2.1,hj.2,by omega,by omega,by omega,hw,
    hu.2.1,by omega,Nat.le_trans h₁ (Nat.mul_le_mul_left i hu.2.2.1),h₅,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.fix_close_place
