import A211384Track22EvenLowReset

/-!
# Every sufficiently separated pair of twice-low indices transfers a doubling square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- A small quotient at twice x. -/
structure OffsetEven (n b x : Nat) : Prop where
  before : Prior n
  pos : 0<x
  below : 4*x<n
  low : Q 2 (2*x)≤b

/-- No large two-step increase at twice x. -/
def OffsetRise (b x : Nat) := a (2*x)≤b*a (2*x-2)

theorem OffsetEven.part (h : OffsetEven n b x) (he : x=r*y)
    (ho : ¬2∣r) : OffsetEven n b y := by
  have hr : 0<r := by omega
  have hx := h.pos
  have hy := Nat.pos_of_mul_pos_left (he ▸ hx : 0<r*y)
  have hl := h.below
  have hi := Nat.le_mul_of_pos_left y hr
  have hc := h.low
  rw [he,Nat.mul_left_comm] at hc
  exact ⟨h.before,hy,by omega,Nat.le_trans (h.before.scale twoPrime
    (by omega : 1<2*y) hr (.inr ho) (by rw [Nat.mul_left_comm r];omega)) hc⟩

theorem OffsetEven.removed (h : OffsetEven n b x) (hd : Removed 2 x d) :
    OffsetEven n b d ∧ 12*d<n := by
  obtain ⟨r,hr,hn,he⟩ := hd
  have hv := hr.large
  have := Nat.mul_le_mul_right d (by omega : 3≤r)
  have := h.below
  exact ⟨h.part he (odd_prime_not_even hr (by omega)),by omega⟩

theorem OffsetEven.factor_step (h : OffsetEven n b x) (he : x=r*y)
    (hr : IsPrime r) (ho : r≠2)
    (hc : ∀ v u, 0<v → 3≤u → ¬2∣u → 4*(u*v)<n →
      a (4*(u*v))*a v≤(b*d)*(a (2*v)*a (u*v)) → 2*(u*v)<t)
    (ht : t≤2*x) : d*Q 2 y<Q 2 x := by
  have hv := hr.large
  have hx := h.pos
  have hy := Nat.pos_of_mul_pos_left (he ▸ hx : 0<r*y)
  have hn := h.below
  apply Nat.lt_of_not_ge
  intro hh
  have h₁ := Nat.mul_le_mul h.low hh
  rw [←q_mul (by decide : 0<2) hx,←Nat.mul_assoc b d] at h₁
  have h₂ := Nat.mul_le_mul_right (a x) h₁
  rw [quot,Nat.mul_assoc (b*d),show 2*2=4 by decide] at h₂
  have h₃ := Nat.mul_le_mul_right (a y) h₂
  rw [Nat.mul_assoc (b*d),Nat.mul_right_comm (Q 2 y),quot] at h₃
  rw [he] at h₃
  exact Nat.not_lt_of_ge ht (he ▸ hc _ _ hy (by omega) (odd_prime_not_even hr (by omega))
    (by omega) h₃)

theorem OffsetEven.wide (hy : OffsetEven n b y) (hx : 20≤x)
    (hh : 6*x≤y) (hn : 12*y<n) (hs : OffsetRise b y) :
    Q 2 x*Q 2 x≤b^3*Q 2 y := by
  let t := 2*y/3
  have ht : 2*y-2≤3*t ∧ 3*t≤2*y := by unfold t;omega
  have hv := hy.before.even_low_third (by omega : 20≤y) hn hy.low hs ht.2 ht.1
  obtain ⟨k,hk,ho,h₁,h₂⟩ := two_odd_above (by omega : 0<x) (by omega : 4*x≤t)
  have h₃ : 2*(k*x)≤(2*k+1)*x := by rw [Nat.add_mul,Nat.mul_assoc];omega
  have ha := hy.before.scale twoPrime (by omega : 1<x) hk (.inr ho) (by omega)
  have hb := hy.before.scale twoPrime (by omega : 1<x) (by omega : 0<2*k+1) (.inr (by omega)) (by omega)
  have hc := Nat.mul_le_mul_right (a t) hv
  rw [quot] at hc
  have hd := Nat.le_trans (term_mono (by omega : y≤2*t))
    (Nat.le_trans hc (Nat.mul_le_mul_left _ (term_mono h₁)))
  have he := Nat.mul_le_mul_left (Q 2 (k*x)) hd
  rw [Nat.mul_left_comm,quot] at he
  have hf := Nat.mul_le_mul_left (Q 2 ((2*k+1)*x)) (Nat.le_trans he
    (Nat.mul_le_mul_left _ (term_mono h₃)))
  rw [Nat.mul_left_comm _ (b^2),quot] at hf
  have hg := Nat.mul_le_mul_right (a (2*y)) hy.low
  rw [quot] at hg
  have hh' := Nat.le_trans hf (Nat.mul_le_mul_left _ (Nat.le_trans
    (term_mono (by omega : 2*((2*k+1)*x)≤2*(2*y))) hg))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [Nat.mul_assoc, Nat.mul_assoc (b^3),quot,Nat.pow_succ b 2,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ hb)) (by
    rw [Nat.mul_left_comm];exact hh')

end A211384Rounding
#print axioms A211384Rounding.OffsetEven.part
#print axioms A211384Rounding.OffsetEven.removed
#print axioms A211384Rounding.OffsetEven.factor_step
#print axioms A211384Rounding.OffsetEven.wide
