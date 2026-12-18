import A211384Aligned20Grid

/-!
# The earlier doubling quotient at the larger prime forces a strict drop
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth
theorem limits (h : Aligned n p q l V) :
    2200<p ∧ 2≤l ∧ 2*q<n := by
  have hn : 5000000<n := lt_of_not_ge (fun hh => bounded _ hh h.bad)
  have hc := h.cofactor.2.2
  have hk := h.size
  have hp : 2200<p := by
    by_contra! hh
    have := Nat.mul_le_mul (show l+1≤2200 by omega) hh
    rw [←h.first] at this
    omega
  have hl : 2≤l := by
    by_contra! he
    have hs := h.quotients.2.1
    rw [show l=1 by omega,mult,one_mul,Nat.div_self (pos _ h.right.pos)] at hs
    have ht := h.quotients.1
    rw [show l=1 by omega,show (1:ℕ)+1=2 by decide] at ht
    have := double_at_prime h.left (by omega)
    omega
  have := Nat.mul_le_mul_right q hl
  rw [←h.second] at this
  omega

theorem even_floor (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2∣l) : 512*a l ≤ 3*V := by
  have h₁ := h.limits
  have ho : ¬2∣q := by
    have := h.right.eq_two_or_odd
    have := h.order
    omega
  have h₂ := even_row he h.right.pos ho h.size hl
    (by rw [mul_comm,←h.second];omega)
  have h₃ := double_floor (small he) (n:=q) (by have := h.order;omega) h₁.2.2
  have h₄ := (Nat.mul_le_mul_right _ h₃).trans h₂
  apply Nat.le_of_mul_le_mul_right _ (pos _ h.right.pos)
  rw [mul_comm q l,←h.second,h.prior] at h₄
  rw [mul_assoc,mul_comm (a l),mul_assoc,mul_comm V]
  exact h₄

theorem prime_square_or_decrease (h : Aligned n p q l V) (hk : (l+1).Prime)
    (he : ¬Decrease n) :
    a (l+1)^2≤V+1 ∧ mult (q-p) (l+1)+(a q-a p)≤ mult (q-p) l := by
  have hl := h.limits.2.1
  have h₀ := h.even_floor he (by have := hk.eq_two_or_odd;omega)
  have h₁ := pos _ h.size
  have hv : a l<V := by omega
  obtain ⟨B,D,hf⟩ := h.fall
  have hp := OMA.A211384.prime_increment _ (by omega : 3≤l+1) hk
  rw [Nat.add_sub_cancel] at hp
  refine ⟨(hf.prime hk (by omega)).2.2.resolve_left (by omega),?_⟩
  obtain ⟨hb,hd,_,_⟩ := hf.exact (by omega)
  have ht : B<D := hb.lt_of_ne (by
    intro hz
    have hh := (hf.strict (by omega)).2.1.mp (by rw [hf.head,hf.prior,hz])
    have := hf.left
    rw [hh.1,mul_one] at this
    omega)
  rw [Nat.add_sub_cancel] at hd
  have := Nat.le_mul_of_pos_left (a q-a p) (show 0<D-B by omega)
  have := hf.zero
  omega

theorem all_drop (h : Aligned n p q l V) (he : ¬Decrease n)
    (hh : ¬Earlier n) (hl : 25≤l) :
    mult (q-p) (l+1)+(a q-a p)≤ mult (q-p) l := by
  by_cases hk : (l+1).Prime
  · exact (h.prime_square_or_decrease hk he).2
  exact le_of_not_gt (fun h₀ => hh (h.drop_descent hl hk h₀).2)

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.limits
#print axioms A211384Reflect19.Aligned.even_floor
#print axioms A211384Reflect19.Aligned.prime_square_or_decrease
#print axioms A211384Reflect19.Aligned.all_drop
