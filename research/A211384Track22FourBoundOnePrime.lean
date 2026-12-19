import A211384Track22FourBoundOneThreshold

/-!
# Three prime divisors forced by the exceptional pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def SingleWindow (p q r s : Nat) :=
  2*p<q ∧ 2*q<r ∧ 2*r<s ∧ 2*r<p*q ∧ r^6<524288*p^5*q^6

theorem single_near_divide (h : SingleNear p (q*k) (r*k)) :
    2*r<p*q ∧ r^6<524288*p^5*q^6 := by
  obtain ⟨hu,hv⟩ := h
  rw [←Nat.mul_assoc,←Nat.mul_assoc p] at hu
  refine ⟨Nat.lt_of_mul_lt_mul_right (by omega : 2*r*k<p*q*k),?_⟩
  rw [Nat.mul_pow,←Nat.mul_assoc p,Nat.mul_pow,Nat.mul_pow] at hv
  apply Nat.lt_of_mul_lt_mul_right (a:=k^6)
  exact Nat.lt_of_lt_of_eq hv (by rw [Nat.pow_succ q 5,Nat.pow_succ k 5];ac_rfl)

theorem SingleSet.window (f : SingleSet n b p A) (h : SinglePair p A w) :
    ∃ q r s x, Factor A q ∧ Factor A r ∧ Factor A s ∧
      A=s*x ∧ w≤x ∧ SingleWindow p q r s := by
  obtain ⟨x,y,z,hx,hy,hz,hw,h₁,h₂,hh⟩ := h
  obtain ⟨q,r,d,hq,hr,_,_,_,he,hf,hg⟩ := hy.common hz f.pos (by omega)
  rw [he,hf] at hh h₂
  obtain ⟨ha,hb⟩ := single_near_divide hh
  have h₃ : 2*q<r := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc];omega : 2*q*d<r*d)
  have h₄ : A=q*z := by rw [hg,he,hf];ac_rfl
  have h₅ : A=r*y := by rw [hg,Nat.mul_comm]
  have h₆ := f.top hz (by omega)
  have h₇ : 2*p<q := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc];omega : 2*p*z<q*z)
  obtain ⟨s,hs,_,h₈⟩ := hx
  have h₉ := Nat.mul_le_mul_left r h₁
  rw [Nat.mul_add,Nat.mul_left_comm r 2,←h₅] at h₉
  have h₁₀ := Nat.mul_pos (by have := hr.large;omega : 0<r) (by decide : 0<100)
  have h₁₁ : 2*r<s := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc];omega : 2*r*x<s*x)
  exact ⟨q,r,s,x,⟨hq,_,h₄⟩,⟨hr,_,h₅⟩,⟨hs,_,h₈⟩,h₈,hw,h₇,h₃,h₁₁,ha,hb⟩

theorem AboveTwo.single_prime (hg : AboveTwo) (b c w : Nat) :
    ∃ u, ∀ n p A, OddBand n b (p*A) → IsPrime p → 17≤p →
      (∀ q, Factor (p*A) q → p≤q) → a (p*A)≤c*modulus (p*A) → u≤p*A →
      ∃ q r s x, Factor A q ∧ Factor A r ∧ Factor A s ∧
        A=s*x ∧ w≤x ∧ SingleWindow p q r s := by
  obtain ⟨i,hi⟩ := hg.single_avoid b c
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨v,hv⟩ := hg.single_exception b c w
  refine ⟨i+j+v,?_⟩
  intro n p A h hp hl hf hm hu
  have hs : SingleSet n b p A :=
    ⟨h,hp,hl,hf,hi n p A h (by omega) hm hp hl hf,hj n _ h (by omega)⟩
  exact hs.window (hv _ _ _ h hp hl hf hm (by omega))

end A211384Rounding
#print axioms A211384Rounding.single_near_divide
#print axioms A211384Rounding.SingleSet.window
#print axioms A211384Rounding.AboveTwo.single_prime
