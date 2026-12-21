import A211384Track22OrbitBowSmall

/-!
# From the inverse at a prime to an earlier doubling equality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_index (hp : IsPrime p) (hj : 2 ≤ j) (he : p=2*j+1)
    {H : Nat} (hm : 0 < m) (hh : 0 < H)
    (hs : H*a p=m*(a (p+1)-a p)+1)
    (ht : (H*Q 2 j+H-1)*(Q 2 j*modulus (j+1)-1)+1 < a (j+1)) :
    Q 2 j=Q 2 (j+1) ∧
    a (p+1)-a p=Q 2 j*(a (j+1)-a j)-1 ∧
    ∃ r, 0 < r ∧ m+H=r*Q 2 j+1 ∧
      r*(a (p+1)-a p)=H*a j+(H-1)*(a (j+1)-a j) := by
  have ha := increases p
  have hb := increases j
  have hk := orbit_junction_two (by omega : 0 < j)
  have hv := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at hv
  have h₁ : Q 2 j*a j+1=a p := by
    rw [quot,prime_step hp (by omega),show p-1=2*j by omega]
  have h₂ : Q 2 (j+1)*a (j+1)=a (p+1) := by rw [quot,show 2*(j+1)=p+1 by omega]
  have h₃ : (m+H)*(Q 2 j*a j+1)=m*(Q 2 (j+1)*a (j+1))+1 := by
    rw [h₁,h₂,Nat.add_mul,hs,Nat.mul_sub]
    have := Nat.mul_le_mul_left m (Nat.le_of_lt ha)
    omega
  have h₄ := Nat.mul_le_mul_left (Q 2 j) (by omega : a (j+1)-a j ≤ modulus (j+1))
  have h₅ := Nat.mul_le_mul_left (H*Q 2 j+H-1) (Nat.sub_le_sub_right h₄ 1)
  obtain ⟨hw,r,hr,h₆,_,h₇⟩ := orbit_bow_equal hb hk
    (by omega : a (j+1)=a j+(a (j+1)-a j)) hm hh h₃ (by omega)
  rw [←hw] at h₂
  have h₈ : a (p+1)-a p=Q 2 j*(a (j+1)-a j)-1 := by
    rw [Nat.mul_sub];omega
  exact ⟨hw,h₈,r,hr,h₆,by rw [h₈,h₇]⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_index
