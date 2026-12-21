import A211384Track22OrbitBowIndex

/-!
# A small remainder of one imposes divisibility at the half-index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_divisor (hp : IsPrime p) (hj : 2 ≤ j) (he : p=2*j+1)
    (hd : a (p+1)-a p ∣ a (p-1))
    (ht : Q 2 j*(Q 2 j*modulus (j+1)-1)+1 < a (j+1)) :
    Q 2 j=Q 2 (j+1) ∧ a (p+1)-a p=Q 2 j*(a (j+1)-a j)-1 ∧
      a (p+1)-a p ∣ a j ∧ Q 2 j ∣ a (p+1)-a (p-1) := by
  have h₁ := prime_step hp (by omega)
  obtain ⟨m,hm⟩ := hd
  have h₂ := positive (by omega : 0 < p-1)
  have h₃ := Nat.pos_of_mul_pos_left (by omega : 0 < (a (p+1)-a p)*m)
  have h₄ : 1*a p=m*(a (p+1)-a p)+1 := by rw [Nat.one_mul,Nat.mul_comm,←hm,h₁]
  obtain ⟨hw,hg,r,_,_,hr⟩ := orbit_bow_index hp hj he h₃ (by decide : 0 < 1) h₄
    (by rw [Nat.one_mul,Nat.add_sub_cancel];exact ht)
  rw [Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at hr
  have h₅ := increases p
  exact ⟨hw,hg,⟨r,by rw [Nat.mul_comm,hr,Nat.add_zero]⟩,⟨a (j+1)-a j,by omega⟩⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_divisor
