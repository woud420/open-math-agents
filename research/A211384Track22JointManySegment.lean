import A211384Track22JointManyRaise

/-!
# Weighted logarithmic cost for the intervals between deletion endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l : List Nat}

def manyBase (b H : Nat) := b^(12*manyScale)*H

theorem ManyCenters.less (h : ManyCenters b A x l) (hy : y≤x) : ManyCenters b A y l :=
  ⟨h.spacing,fun _ hi => ⟨Nat.le_trans (Nat.mul_le_mul_left _ hy) (h.limits _ hi).1,
    (h.limits _ hi).2⟩⟩

theorem many_scale_bound (hd : d≤30) (hb : 0<b)
    (hl : q^(2^d)≤(b^4)^(2^d)*H) : q^manyScale≤(manyBase b H)^(2^(30-d)) := by
  have he : 2^d*2^(30-d)=manyScale := by rw [←Nat.pow_add,show d+(30-d)=30 by omega];rfl
  have hv : (b^4)^(2^d)*H≤manyBase b H := by
    rw [←Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb
      (by have := Nat.pow_le_pow_of_le (by decide : 1<2) hd;unfold manyScale;omega))
  have hf := Nat.pow_le_pow_left (Nat.le_trans hl hv) (2^(30-d))
  rw [←Nat.pow_mul,he] at hf
  exact hf

theorem ManyCenters.segment (h : ManyCenters b A (y/10) l)
    (hn : Prior n) (hh : 2*A<n) (ha : ∀ i, 1<i → i≤A → Q 2 i≤H)
    (hb : 0<b) (hx : 1<x) (hy : x≤y) (ht : y≤A)
    (hi : 1≤i) (hu : i≤l.length) (hv : (i-1)/2≤30) :
    ∃ k, ManyBill A (manyBase b H) x y k 1 ∧
      10000*k≤manyRate i*2^(30-(i-1)/2)*(y.log2-x.log2) := by
  obtain ⟨m,hm,hm',hf,h₀⟩ := many_rate_bound hi
  obtain ⟨k,hk,he,hj,hg⟩ := five_exponent hm (by omega) hf hx hy
  let D := 2^(30-(i-1)/2)
  have hs : 10000*(D*k)≤manyRate i*D*(y.log2-x.log2) := by
    have hh' := Nat.mul_le_mul_left D hg
    rw [Nat.mul_left_comm D 10000,←Nat.mul_assoc D (manyRate i),Nat.mul_comm D (manyRate i)] at hh'
    exact hh'
  have hl := Nat.le_mul_of_pos_left x (Nat.pow_pos (by omega : 0<m) (n:=k))
  refine ⟨D*k,⟨[m^k*x],by simp,by simp;omega,?_⟩,hs⟩
  have h₁ : a (m^k*x)^manyScale≤(manyBase b H)^(D*k)*a x^manyScale := by
    rcases he with he|he
    · rw [he,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
    have h₂ : ∀ d, 1<d → d≤y/10^9 → Q m d^manyScale≤(manyBase b H)^D := by
      intro d hd hu'
      rcases h₀ with ⟨rfl,h₃⟩|⟨rfl,h₃⟩
      · exact many_scale_bound hv hb ((h.less (by omega : d≤y/10)).three hn hh ha hb hd (by omega))
      exact many_scale_bound hv hb ((h.less (by omega : 3*d≤y/10)).five hn hh ha hb hd (by omega))
    have h₄ := many_power hm h₂ hx (by omega : m^k*x≤y/10^9)
    rw [←Nat.pow_mul] at h₄
    have h₅ := Nat.mul_le_mul_right (a x^manyScale) h₄
    rw [←Nat.mul_pow,quot] at h₅
    exact h₅
  rw [fee_cons,fee_nil,Nat.mul_one,Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ h₁)
  rw [←Nat.mul_pow,quot]
  exact Nat.pow_le_pow_left (term_mono hj) _

end A211384Rounding
#print axioms A211384Rounding.ManyCenters.less
#print axioms A211384Rounding.ManyCenters.segment
