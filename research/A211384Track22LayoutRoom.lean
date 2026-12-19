import A211384Track22LayoutInsert

/-!
# A uniform allowance for all the odd quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 400000

theorem layout_room (hl : i≤32) (hk : 100000≤k) (hp : 2^(10000*k+100)≤p) :
    2^(9996*k)*(4*(2*(2^11000+1))^i)≤p := by
  have h₀ : 2*(2^11000+1)≤2^11002 := by decide
  have h₁ := Nat.le_trans (Nat.pow_le_pow_left h₀ i)
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0<2)) hl)
  rw [←Nat.pow_mul] at h₁
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 h₁))
  rw [show (4:Nat)=2^2 by decide,←Nat.pow_add,←Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_of_le (by decide) (by omega)) hp

theorem layout_block (hp : 1000000100≤p.log2) :
    ∃ k, 100000≤k ∧ 2^(10000*k+100)≤p ∧ p<2^(10000*(k+1)+100) := by
  let k := (p.log2-100)/10000
  have hh : 100000≤k ∧ 10000*k+100≤p.log2 ∧ p.log2+1≤10000*(k+1)+100 := by
    unfold k;omega
  have hz : p≠0 := by intro h;subst p;exact (by decide : ¬1000000100≤Nat.log2 0) hp
  exact ⟨k,hh.1,Nat.le_trans (Nat.pow_le_pow_of_le (by decide) hh.2.1)
    (Nat.log2_self_le hz), Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_of_le (by decide) hh.2.2)⟩

theorem layout_bound (hb : 0<b) (hd : 0<d) (hk : 100000≤k)
    (hc : d^(9996*k)≤b*(b^12*d)^(9995*k)) : d≤b^120000 := by
  rw [show 9996*k=k+9995*k by omega, Nat.pow_add,Nat.mul_pow,
    ←Nat.pow_mul,←Nat.mul_assoc,Nat.mul_comm b,←Nat.pow_succ] at hc
  have hi := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hd)
  apply (Nat.pow_le_pow_iff_left (by omega : k≠0)).mp
  rw [←Nat.pow_mul]
  exact Nat.le_trans hi (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.layout_room
#print axioms A211384Rounding.layout_block
#print axioms A211384Rounding.layout_bound
