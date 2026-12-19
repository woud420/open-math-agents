import A211384Track22Eventual

/-!
# Low doubling quotients at powers and their predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.odd_divisor (h : Prior n) (hy : 1<y) (ho : ¬2∣x)
    (hd : y∣x) (hn : 2*x<n) : Q 2 y≤Q 2 x := by
  obtain ⟨u,he⟩ := hd
  rw [Nat.mul_comm] at he
  subst x
  have hu : ¬2∣u := fun hd => ho (Nat.dvd_trans hd (Nat.dvd_mul_right ..))
  have h₁ : 0<u := by omega
  exact h.scale twoPrime hy h₁ (.inr hu) hn

theorem Prior.low_div (h : Prior n) (hd : d∣x) (ho : ¬2∣d)
    (hy : 1<x/d) (hn : 2*x<n) (hc : Q 2 x≤b) : Q 2 (x/d)≤b := by
  have he := Nat.mul_div_cancel' hd
  have hm := h.scale twoPrime hy (by omega : 0<d) (.inr ho) (by rw [he]; exact hn)
  rw [he] at hm
  exact Nat.le_trans hm hc

theorem power_modulus (hp : IsPrime p) (k : Nat) :
    modulus (p*p^k)=a (p^k) := by
  have hl := hp.large
  have hx := Nat.pow_pos (by omega : 0<p) (n:=k)
  rw [←pitch hl hx,modulus_repeated hp hx (hp.power_cover p k),Nat.one_mul]

theorem back_power (hp : IsPrime p) (ho : 3≤p)
    (hc : Q 2 (p*p^k)≤b) (hg : b<Q 3 (p^k)) :
    Q 2 (p*p^k-1)≤b := by
  have hx := Nat.pow_pos (by omega : 0<p) (n:=k)
  have ht := Nat.le_mul_of_pos_right p hx
  apply Nat.le_of_not_lt
  intro hh
  have hm := priced_step (by omega) hc hh
  rw [power_modulus hp] at hm
  have hu := Nat.mul_le_mul_right (a (p^k)) (show b+1≤Q 3 (p^k) by omega)
  rw [quot] at hu
  exact Nat.not_le_of_lt hm (Nat.le_trans hu (term_mono (Nat.mul_le_mul_right _ ho)))

theorem low_thirds (hx : 20≤x) (hu : x-1≤5*u) (hu' : 5*u≤x)
    (hv : x-1≤3*v) (hv' : 3*v≤x) (ha : Q 2 u≤b) (hb : Q 2 v≤b) :
    Q 3 u≤b*b := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<u))
  rw [quot,Nat.mul_assoc]
  exact low_chain (by omega) (by omega) (by omega) ha hb

end A211384Rounding
#print axioms A211384Rounding.Prior.odd_divisor
#print axioms A211384Rounding.Prior.low_div
#print axioms A211384Rounding.power_modulus
#print axioms A211384Rounding.back_power
#print axioms A211384Rounding.low_thirds
