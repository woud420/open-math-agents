import A211384Track22TriPrime

/-!
# Dyadic cost up to two endpoints, retaining a final quotient at odd scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def triEnd (p x : Nat) := 2^(p.log2-17)*x

theorem tri_end_fit (hp : 17≤p.log2) (hx : 1<x) :
    1<triEnd p x ∧ 100000*triEnd p x≤p*x ∧ p*x≤300001*triEnd p x := by
  have hh : 0<p := by
    by_cases he : p=0
    · rw [he,show (0:Nat).log2=0 by decide] at hp
      omega
    omega
  have h₁ := Nat.log2_self_le (by omega : p≠0)
  have h₂ := Nat.lt_log2_self (n:=p)
  let j := p.log2-17
  have he : p.log2=17+j := by unfold j;omega
  have hu : p.log2+1=18+j := by omega
  rw [he,Nat.pow_add] at h₁
  rw [hu,Nat.pow_add] at h₂
  have h₃ := Nat.mul_le_mul_right (2^j) (by decide : 100000≤2^17)
  have h₄ := Nat.mul_le_mul_right (2^j) (by decide : 2^18≤300001)
  have hi := Nat.mul_le_mul_right x (Nat.le_trans h₃ h₁)
  have hj := Nat.mul_le_mul_right x (Nat.le_trans (Nat.le_of_lt h₂) h₄)
  rw [Nat.mul_assoc] at hi hj
  exact ⟨Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _
    (Nat.pow_pos (by decide : 0<2))),hi,hj⟩

theorem HighAt.tri_one_cost (h : HighAt t d) (hp : 17≤p.log2) (hx : 1<x)
    (ht : triEnd p x≤t) (hk : p.log2≤k) :
    Q p x≤Q 300001 (triEnd p x)*Q 2 d^k := by
  obtain ⟨_,_,hl⟩ := tri_end_fit hp hx
  let j := p.log2-17
  have hh : 2^j≤2^(j+1) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hv := dyadic_bound h.best hx ht hh
  have h₁ := Nat.le_trans hv (Nat.pow_le_pow_right (q_pos (by decide : 0<2)
    (by have := h.large;omega : 0<d)) (by unfold j;omega : j+1≤k))
  have h₂ := Nat.mul_le_mul_right (a x) h₁
  rw [quot] at h₂
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.mul_assoc]
  have h₃ := Nat.mul_le_mul_left (Q 300001 (triEnd p x)) h₂
  change Q 300001 (triEnd p x)*a (triEnd p x)≤_ at h₃
  rw [quot] at h₃
  exact Nat.le_trans (term_mono hl) h₃

def triFee (p q r : Nat) := Q 300001 (triEnd p q)*Q 300001 (triEnd p r)

theorem tri_upper (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hh : q<r) (hl : 17≤p.log2) (hk : p.log2≤k)
    (hd : HighAt (TriEarly (p*q) (p*r)) d) (hi : HighAt (p*r/100000) i)
    (hm : a (p*(q*r))≤b*modulus (p*(q*r))) :
    Q p (q*r)≤b*(triFee p q r*(Q 2 d*Q 2 i)^k) := by
  have hl₁ := (tri_end_fit hl hq.large).2.1
  have hl₂ := (tri_end_fit hl hr.large).2.1
  have hh' := Nat.mul_le_mul_left p (Nat.le_of_lt hh)
  have ha := hd.tri_one_cost hl hq.large (by unfold TriEarly;omega) hk
  have hb := hi.tri_one_cost hl hr.large (by omega) hk
  have hv := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm,←Nat.mul_pow] at hv
  exact Nat.le_trans (three_upper hp hq hr hm) (Nat.mul_le_mul_left _ hv)

end A211384Rounding
#print axioms A211384Rounding.tri_end_fit
#print axioms A211384Rounding.HighAt.tri_one_cost
#print axioms A211384Rounding.tri_upper
