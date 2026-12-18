import A211384Track21Interior

/-!
# A smaller unit step at the first interior multiple

Write k=l+1 and compare k(ld+1) to its predecessor l(kd+1).
When the row at ld+1 is unchanged and ld+1 is a unit step,
the rise at kd+1 determines whether the lower quotient can fall.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


private theorem predecessor_cost (hv : 2≤V) (hx : 0< x) (hs : x< y)
    (ht : (V-1)*(y-x) ≤ x) (h₀ : V*x< s*y) (h₁ : s*y<V*x+(V+1)) :
    y=x+1 ∧ s=V ∧ s*y+1=V*x+(V+1) := by
  have h₂ : V≤ s := by
    by_contra! hh
    have h₃ := Nat.mul_le_mul_right y (show s≤V-1 by omega)
    rw [Nat.mul_sub,Nat.sub_mul V 1 x,one_mul] at ht
    have := Nat.le_mul_of_pos_left x (show 0<V by omega)
    have := Nat.mul_le_mul_left (V-1) hs.le
    rw [Nat.sub_mul V 1 x,one_mul] at this
    omega
  have h₃ := Nat.mul_le_mul_left V hs
  rw [Nat.mul_succ] at h₃
  have h₄ := Nat.mul_le_mul_right y h₂
  have h₅ := Nat.eq_of_mul_eq_mul_left (by omega : 0<V)
    (show V*y=V*(x+1) by rw [Nat.mul_succ];omega)
  have h₆ := Nat.eq_of_mul_eq_mul_right (by omega : 0< y)
    (show s*y=V*y by omega)
  exact ⟨h₅,h₆,by omega⟩

theorem first_descent (g : ExactWidth n l V d)
    (hd : 26≤ d) (hn : (l+1)*(l*d+1)< n)
    (hf : mult (l+1) (l*d+1)=V+1)
    (hp : a (l*d+1)=a (l*d)+1)
    (hc : (V-1)*(a ((l+1)*d+1)-a ((l+1)*d))≤ a ((l+1)*d)) :
    a ((l+1)*d+1)=a ((l+1)*d)+1 ∧
    Bad ((l+1)*(l*d+1)) ∧ Earlier n := by
  have hl := g.height
  have hv : 2≤V := hl.trans ((mult_lower (show 0< d by omega) l).trans_eq g.low)
  have h₀ : l*((l+1)*d+1)+1=(l+1)*(l*d+1) := by ring
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self ((l+1)*d))
    (show 0< l by omega))
  have h₂ := increasing (by omega : l*((l+1)*d+1)<(l+1)*(l*d+1))
  have h₃ : a ((l+1)*(l*d+1))=V*a ((l+1)*d)+(V+1) := by
    rw [mult_eq (l+1) (l*d+1),hf,hp,mult_eq l d,g.low,mult_eq (l+1) d,g.high]
    ring
  rw [mult_eq l ((l+1)*d),g.across,mult_eq l ((l+1)*d+1)] at h₁
  rw [h₃,mult_eq l ((l+1)*d+1)] at h₂
  have hx := pos _ (Nat.mul_pos (Nat.succ_pos l) (show 0< d by omega))
  obtain ⟨hu,_,he⟩ := predecessor_cost hv hx (increasing (Nat.lt_succ_self _)) hc h₁ h₂
  have h₄ := Nat.le_mul_of_pos_left d (show 0< l by omega)
  have h₅ := Nat.mul_lt_mul_of_pos_left (show 1< l*d+1 by omega) (Nat.succ_pos l)
  rw [mul_one] at h₅
  have h₆ := Nat.le_mul_of_pos_left (l*d+1) (by omega : 0<l+1)
  have hb : Bad ((l+1)*(l*d+1)) := by
    refine ⟨by omega,Nat.not_prime_of_dvd_of_ne (dvd_mul_right (l+1) (l*d+1))
      (by omega) h₅.ne,by omega,by omega,?_⟩
    rw [h₃,show (l+1)*(l*d+1)-1=l*((l+1)*d+1) by omega,mult_eq l]
    exact he.symm
  exact ⟨hu,hb,_,hn,hb⟩

theorem reduced_descent (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1)
    (hp : (l*d+1).Prime)
    (hc : (V-1)*(a ((l+1)*d+1)-a ((l+1)*d))≤ a ((l+1)*d)) :
    a ((l+1)*d+1)=a ((l+1)*d)+1 ∧ Bad ((l+1)*(l*d+1)) ∧ Earlier n := by
  obtain ⟨hd,_,g,_⟩ := reduced_width h he ht ho (fun _ _ hu => hu)
  have hl := g.height
  have f := width_start h he
  rw [ht] at f
  have hv : 2∣d := by
    have := h.left.eq_two_or_odd
    have := h.right.eq_two_or_odd
    have := h.odd
    have := h.order
    exact (Nat.prime_two.dvd_mul.mp (show 2∣(l+1)*d by omega)).resolve_left ho
  have hf := interior_row f g he (by omega) hv (by omega) ho le_rfl
    (Nat.le_succ (l*d)) (show l*d+1≤(l+1)*d by rw [add_mul,one_mul];omega)
  have hi := Nat.le_mul_of_pos_left d (show 0< l by omega)
  have hn : (l+1)*(l*d+1)< n := by
    rw [h.first]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos l)
    have := h.cofactor.1
    rw [ht,mul_left_comm] at this
    have := Nat.mul_le_mul_right (l*d) (show 2≤ l+1 by omega)
    omega
  exact first_descent g (by omega) hn (hf.trans g.high)
    (by simpa using OMA.A211384.prime_increment _ (by omega : 3≤ l*d+1) hp) hc

theorem reduced_pair (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1)
    (hp : (l*d+1).Prime) (hq : ((l+1)*d+1).Prime) :
    Bad ((l+1)*(l*d+1)) ∧ Earlier n := by
  apply (reduced_descent h he ht ho hp ?_).2
  obtain ⟨hd,_,g,_⟩ := reduced_width h he ht ho (fun _ _ hu => hu)
  have hx := Nat.le_mul_of_pos_left d (by omega : 0<l+1)
  have hy := OMA.A211384.prime_increment _ (by omega : 3≤(l+1)*d+1) hq
  rw [Nat.add_sub_cancel] at hy
  rw [hy,Nat.add_sub_cancel_left,mul_one,mult_eq (l+1),g.high]
  exact (show V-1≤V+1 by omega).trans (Nat.le_mul_of_pos_right _ (pos _ (by omega)))

end A211384Track20
#print axioms A211384Track20.first_descent
#print axioms A211384Track20.reduced_descent
#print axioms A211384Track20.reduced_pair
