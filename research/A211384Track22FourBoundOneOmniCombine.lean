import A211384Track22FourBoundOneOmniPack

/-!
# Paying the exceptional bill and the two ordinary terminal cases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem omni_mix {X Y Z H : Nat} (g : OmniRate p k j m)
    (hb : 0<b) (hz : 0<Z)
    (h₁ : X^2*Z≤b^6*Y) (h₂ : Z^2≤b^2*Y)
    (hh : H≤b^(2*m)*Z^(j+1)) :
    X^(2*(k+1))*H ≤ b^(10*m)*Y^(m-(k+1)) := by
  have h₀ := g.big
  have h₃ := g.pay
  have hv := Nat.pow_le_pow_left h₁ (k+1)
  have hw := Nat.pow_le_pow_left h₂ (m-2*(k+1))
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hv
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hw
  have h₄ : Z^(j+1)≤Z^((k+1)+2*(m-2*(k+1))) :=
    Nat.pow_le_pow_right hz (by omega)
  have h₅ := Nat.le_trans hh (Nat.mul_le_mul_left _ h₄)
  rw [Nat.pow_add] at h₅
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
  rw [Nat.mul_left_comm,←Nat.mul_assoc (X^_),Nat.mul_left_comm (b^(2*m))]
  have h₆ := Nat.mul_le_mul hv hw
  rw [Nat.mul_mul_mul_comm (b^_),←Nat.pow_add,←Nat.pow_add] at h₆
  rw [Nat.mul_left_comm _ (b^(2*m))]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₆)
  rw [←Nat.mul_assoc,←Nat.pow_add,show k+1+(m-2*(k+1))=m-(k+1) by omega]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

theorem SingleInter.flex_last (f : SingleInter n b p A t) (g : TwinRate p k)
    (hd : Removed p A d) (ht : t≤d) (hc : (p*d)%3=1) :
    halfQ (p*d)^(2*(k+1))≤b^(2*(k+1)+1)*Q p A := by
  rcases g.floor with he|he
  · have hv := Nat.pow_le_pow_left (f.final hd ht) (2*(k+1))
    rw [Nat.mul_pow] at hv
    apply Nat.le_trans hv
    rw [Nat.pow_succ b (2*(k+1)),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (f.top_bill he (by have := hd.lt f.pos;omega))
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := f.top hd (by omega)
  have h₃ := Nat.mul_le_mul_right d h₀
  have h₄ := f.third hd ht hc
  have h₅ := Nat.mul_le_mul_right A he
  rw [Nat.mul_assoc (500^_),Nat.mul_assoc 500,Nat.mul_assoc 2] at h₅
  have h₆ := f.before.flex_pack (by omega : 10000≤(p*d-1)/3) (by omega : p*d=3*((p*d-1)/3)+1)
    h₄ (by omega) h₅ f.low.2.1
  have h₇ := Nat.mul_le_mul_right (a (p*A)) f.low.2.2
  rw [quot] at h₇
  apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
  rw [Nat.pow_succ b (2*(k+1)),Nat.mul_assoc _ _ (a A),quot,Nat.mul_assoc,
    show 2*(k+1)=2*k+1+1 by omega]
  exact Nat.le_trans h₆ (Nat.mul_le_mul_left _ h₇)


theorem SingleInter.short (f : SingleInter n b p A t) (g : OmniRate p k j m)
    (hd : Removed p A d) (ht : t≤d) :
    halfQ (p*d)*Q p d≤b^(2*m+2)*Q p A := by
  have h₀ := g.baseRoom
  have h₁ := g.small
  have h₂ := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : k+2≤2*k+1)
  rw [Nat.pow_succ 2 (2*k),Nat.pow_mul] at h₂
  have h₃ : 2^(k+2)<p := by change 2^(k+2)≤4^k*2 at h₂;omega
  have hv := Nat.mul_le_mul (f.final hd ht) (f.last_bill g hd ht)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_succ',←Nat.pow_succ'] at hv
  apply Nat.le_trans hv
  rw [Nat.pow_succ b (2*m+1),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (f.top_bill h₃ (by have := hd.lt f.pos;omega))

theorem SingleInter.payment (f : SingleInter n b p A t) (g : OmniRate p k j m)
    (hd : Removed p A d) (hz : Removed p A z) (hl : d<z)
    (ht : t≤d) (he : (p*d)%3=1) :
    halfQ (p*d)^(2*(k+1))*Q p z≤b^(14*m)*Q p A := by
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have h₀ := g.pay
  have hv := Nat.pow_le_pow_left (f.end_pair hd hz hl ht he) (k+1)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hv
  apply Nat.le_trans (Nat.mul_le_mul_right _ hv)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (f.end_bill g hz (by omega)))
  rw [←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.omni_mix
#print axioms A211384Rounding.SingleInter.flex_last
#print axioms A211384Rounding.SingleInter.short
#print axioms A211384Rounding.SingleInter.payment
