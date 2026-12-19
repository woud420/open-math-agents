import A211384Track22JointManyCombined
import A211384Track22LayoutInsert

/-!
# Insertion room for the bounded number of normalized factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H D : Nat} {l : List Nat}

set_option exponentiation.threshold 12000

theorem many_room (hl : i≤1830) (hk : 1000000≤k) (hp : 2^(10000*k+100)≤p) :
    2^(9975*k)*(4*(2*fiveWidth)^i)≤p := by
  have h₀ : 2*fiveWidth≤2^11002 := by decide
  have h₁ := Nat.le_trans (Nat.pow_le_pow_left h₀ i)
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0<2) (n:=11002)) hl)
  rw [←Nat.pow_mul] at h₁
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 h₁))
  generalize hv : 11002*1830=v
  rw [show (4:Nat)=2^2 by decide,←Nat.pow_add 2 2 v,←Nat.pow_add 2 (9975*k)]
  exact Nat.le_trans (Nat.pow_le_pow_of_le (by decide) (by omega)) hp

theorem many_block (hp : 100000000000≤p.log2) :
    ∃ k, 1000000≤k ∧ 2^(10000*k+100)≤p ∧ p<2^(10000*(k+1)+100) := by
  let k := (p.log2-100)/10000
  have hh : 1000000≤k ∧ 10000*k+100≤p.log2 ∧ p.log2+1≤10000*(k+1)+100 := by
    unfold k;omega
  have hz : p≠0 := by intro h;subst p;exact (by decide : ¬100000000000≤Nat.log2 0) hp
  exact ⟨k,hh.1,Nat.le_trans (Nat.pow_le_pow_of_le (by decide) hh.2.1)
    (Nat.log2_self_le hz), Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_of_le (by decide) hh.2.2)⟩

theorem many_cancel (hb : 0<b) (hd : 0<H) (hk : 1≤k) (hD : 0<D) (hm : 1≤m)
    (h : (H^(9975*k))^D≤b^D*(b^(12*m)*H)^(9974*D*k)) :
    H≤b^(100000000*m) := by
  have he : 9975*k*D=D*k+9974*D*k := by
    rw [Nat.mul_right_comm 9975,←Nat.add_mul,Nat.add_comm D,←Nat.succ_mul]
  rw [←Nat.pow_mul,he,Nat.pow_add,Nat.mul_pow,←Nat.mul_assoc,←Nat.pow_mul,←Nat.pow_add b] at h
  have hv := Nat.le_of_mul_le_mul_right h (Nat.pow_pos hd)
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt (Nat.mul_pos hD hk))).mp
  rw [←Nat.pow_mul]
  apply Nat.le_trans hv
  apply Nat.pow_le_pow_right hb
  have ht : D≤m*(D*k) := Nat.le_trans (Nat.le_mul_of_pos_right D hk)
    (Nat.le_mul_of_pos_left _ hm)
  rw [Nat.mul_assoc 9974,←Nat.mul_assoc (12*m),Nat.mul_right_comm 12 m,
    Nat.mul_assoc (12*9974),Nat.mul_assoc 100000000]
  omega

end A211384Rounding
#print axioms A211384Rounding.many_room
#print axioms A211384Rounding.many_block
#print axioms A211384Rounding.many_cancel
