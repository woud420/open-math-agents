import A211384Reflect19Rows

/-!
# A quotient drop at the smaller cofactor

Write t=q−p, G=a(q)−a(p) and k=l+1. The two endpoint
quotients have the form U=a(k)B, V=a(l)D. The earlier
quotients at t are therefore GB at k and GD at l.
When k is composite and at least 26, nondecrease yields
a counterexample at k. Otherwise the drop is E G where
B(a(k)−a(l))=E a(l)+1 and D(a(k)−a(l))=E a(k)+1.
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}


namespace Aligned

variable {B D E t G F : ℕ}

structure Fall (k t G V B D : ℕ) : Prop where
  zero : 0<G
  first : 0<B
  second : 0<D
  left : V+1=a k*B
  right : V=a (k-1)*D
  head : mult t k=G*B
  prior : mult t (k-1)=G*D
  charge : a t∣G

theorem fall (h : Aligned n p q l V) :
    ∃ B D, Fall (l+1) (q-p) (a q-a p) V B D := by
  obtain ⟨h₀,h₁,h₂⟩ := h.cofactor
  obtain ⟨_,hv,_,_,⟨B,hB⟩,⟨D,hD⟩⟩ := h.quotients
  have hv' : 0<V := by rw [←hv];exact h.size.trans (mult_lower h.right.pos _)
  have h₃ := h.width.1
  have h₄ := OMA.A211384.prime_increment p h.odd h.left
  have h₅ := OMA.A211384.prime_increment q (h.odd.trans h.order.le) h.right
  have h₆ := increasing h.order
  have h₇ : (V+1)*(a q-a p)=a (q-1) := by rw [add_mul,one_mul,h₃];omega
  refine ⟨B,D,Nat.sub_pos_of_lt h₆,Nat.pos_of_mul_pos_left (by omega : 0<a (l+1)*B),
    Nat.pos_of_mul_pos_left (by omega : 0<a l*D),hB,by simpa using hD,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (pos _ (show 0<l+1 by omega))
    rw [←mult_eq,mul_comm (q-p),←h₁,←h₇,hB]
    ring
  · rw [Nat.add_sub_cancel]
    apply Nat.eq_of_mul_eq_mul_right (pos _ h.size)
    rw [←mult_eq,mul_comm (q-p),←h₀,←h₃,hD]
    ring
  rw [show a q-a p=a (q-1)-a (p-1) by omega]
  exact Nat.dvd_sub (term_dvd (by rw [h₁];exact dvd_mul_left ..))
    (term_dvd (by rw [h₀];exact dvd_mul_left ..))

theorem Fall.exact (f : Fall k t G V B D) (hk : 2≤k) :
    B≤D ∧ (D-B)*G=mult t (k-1)-mult t k ∧
    B*(a k-a (k-1))=(D-B)*a (k-1)+1 ∧
    D*(a k-a (k-1))=(D-B)*a k+1 := by
  have h₀ := f.left
  have h₁ := f.right
  have h₂ := f.first
  have h₃ := increasing (show k-1<k by omega)
  have h₄ := pos _ (show 0<k-1 by omega)
  have h₅ : B≤D := by
    by_contra! hh
    have := Nat.mul_le_mul_left (a k) hh
    rw [Nat.mul_succ] at this
    have := Nat.mul_le_mul_right D h₃.le
    omega
  have h₆ := Nat.mul_le_mul_right (a (k-1)) h₅
  have h₇ := Nat.mul_le_mul_right (a k) h₅
  rw [mul_comm (a k) B] at h₀
  rw [mul_comm (a (k-1)) D] at h₁
  rw [f.prior,f.head,←Nat.mul_sub,mul_comm G,Nat.mul_sub B,Nat.mul_sub D,
    Nat.sub_mul,Nat.sub_mul,Nat.sub_mul]
  omega

theorem Fall.strict (f : Fall k t G V B D) (hk : 2≤k) :
    mult t k≤ mult t (k-1) ∧
    (mult t (k-1)≤ mult t k ↔ B=1 ∧ D=1 ∧ a k=a (k-1)+1) ∧
    (B<D → a t≤ mult t (k-1)-mult t k) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := f.exact hk
  have h₃ := f.zero
  rw [f.prior,f.head]
  refine ⟨Nat.mul_le_mul_left _ h₀,⟨fun hh => ?_,fun ⟨hh,hh',_⟩ => by rw [hh,hh']⟩,?_⟩
  · have h₄ := Nat.le_of_mul_le_mul_left hh h₃
    rw [show D-B=0 by omega,zero_mul,zero_add] at h₂
    have h₅ := Nat.eq_one_of_mul_eq_one_right h₂
    have h₆ := Nat.eq_one_of_mul_eq_one_left h₂
    omega
  intro hh
  rw [←Nat.mul_sub]
  exact (Nat.le_of_dvd h₃ f.charge).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem Fall.cost (f : Fall k t G V B D) (hk : 3≤k)
    (he : B<D) (hf : a k=F*M k) :
    (D-B)*F < D ∧ (D-B)*(F-1)<B ∧
      (D-B)*a k < D*M k := by
  have h₀ := (f.exact (by omega)).2.2.2
  have h₁ := Nat.mul_le_mul_left D (greedy k hk)
  have h₂ : (D-B)*a k<D*M k := by omega
  have h₃ : (D-B)*F<D := Nat.lt_of_mul_lt_mul_right
    (show (D-B)*F*M k<D*M k by rw [mul_assoc,←hf];exact h₂)
  have := f.first
  rw [Nat.mul_sub,mul_one]
  exact ⟨h₃,by omega,h₂⟩

theorem drop_descent (h : Aligned n p q l V) (hl : 25≤l) (hc : ¬(l+1).Prime)
    (hs : mult (q-p) l < mult (q-p) (l+1) + (a q-a p)) :
    Bad (l+1) ∧ Earlier n := by
  obtain ⟨B,D,hf⟩ := h.fall
  obtain ⟨h₀,h₁,_,_⟩ := hf.exact (by omega)
  rw [Nat.add_sub_cancel] at h₁
  have h₂ : D≤B := by
    by_contra! hh
    have := Nat.le_mul_of_pos_left (a q-a p) (show 0<D-B by omega)
    have := hf.zero
    omega
  have h₃ := ((hf.strict (by omega)).2.1.mp (by rw [hf.prior,hf.head];exact Nat.mul_le_mul_left _ h₂)).2.2
  rw [Nat.add_sub_cancel] at h₃
  have h₄ : Bad (l+1) := ⟨by omega,hc,by omega,by omega,h₃⟩
  exact ⟨h₄,l+1,by rw [h.first];exact lt_mul_of_one_lt_right (by omega) h.left.one_lt,h₄⟩

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.fall
#print axioms A211384Reflect19.Aligned.Fall.exact
#print axioms A211384Reflect19.Aligned.Fall.strict
#print axioms A211384Reflect19.Aligned.Fall.cost
#print axioms A211384Reflect19.Aligned.drop_descent
