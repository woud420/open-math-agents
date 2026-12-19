import A211384Track22Row

/-!
# Transferring two doubling bounds to a semiprime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem odd_prime_not_even (hp : IsPrime p) (hh : 3≤p) : ¬2∣p := by
  intro hd
  rcases hp.factors 2 hd with hd|hd <;> omega

theorem split_offset (hp : IsPrime p) (hq : IsPrime q) (hh : 3≤p) (hl : p≤q) :
    ∃ x y, 0<x ∧ 0<y ∧ 2*x=p-1 ∧ q-1≤2*y ∧ 2*y≤q+1 ∧ ¬2∣y := by
  have h₁ := odd_prime_not_even hp hh
  have h₂ := odd_prime_not_even hq (by omega)
  by_cases h : 4∣q-1
  · exact ⟨(p-1)/2,(q+1)/2,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨(p-1)/2,(q-1)/2,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem offset_lt (hh : 3≤p) (hl : p≤q) (he : 2*x=p-1) (hu : 2*y≤q+1) :
    x*(y*4)<p*q := by
  have ht := Nat.mul_le_mul_left (2*x) hu
  rw [Nat.mul_mul_mul_comm,show 2*2=4 by decide,Nat.mul_comm 4,Nat.mul_assoc x y] at ht
  have := Nat.le_mul_of_pos_right p (by omega : 0<q)
  rw [he,Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at ht
  omega

theorem Prior.doubled (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hh : 3≤p)
    (hl : p≤q) (hn : p*q<n) (hb : Lower n 2 t b) (ht : t≤p-1) :
    b*a (p-1)*(b*a (q-1)) < a (p*q)*6 := by
  obtain ⟨x,y,hx,hy,he,hd,hu,ho⟩ := split_offset hp hq hh hl
  have hs := offset_lt hh hl he hu
  have hi := h.product hx hy (by decide : 1<4) (.inr ho) (Nat.lt_trans hs hn)
  have h₁ := Nat.mul_le_mul_left q hh
  rw [Nat.mul_comm q p,Nat.mul_comm q 3] at h₁
  have h₂ := hb (2*x) (by omega) (by omega)
  have h₃ := hb (2*y) (by omega) (by omega)
  have h₄ := Nat.mul_le_mul_right (a (2*x)) h₂
  have h₅ := Nat.mul_le_mul_right (a (2*y)) h₃
  rw [quot,show 2*(2*x)=x*4 by omega,he] at h₄
  rw [quot,show 2*(2*y)=y*4 by omega] at h₅
  have ha := Nat.le_trans (Nat.mul_le_mul_left b (term_mono hd)) h₅
  have hg := gap (Nat.le_of_lt hs)
  rw [show a 4=6 by decide] at hi
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul h₄ ha) hi) (by omega)

end A211384Rounding
#print axioms A211384Rounding.split_offset
#print axioms A211384Rounding.offset_lt
#print axioms A211384Rounding.Prior.doubled
