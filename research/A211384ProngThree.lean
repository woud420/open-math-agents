import A211384ProngTwice

/-!
# An earlier counterexample from a drop at 2r with lower quotient three
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem third_descent {r : ℕ} (hr : r.Prime) (hl : 14≤r)
    (hv : mult 2 (2*r)=2) (hw : 2 < mult 2 (2*r-1))
    (hk : mult 2 r=3) :
    Bad (2*r-1) ∨ Bad (4*r-1) ∨ Bad (4*r) := by
  obtain ⟨_,_,hL,hA,_⟩ := twice_prime hr (by omega) hv hw
  rw [hk] at hA
  have h₀ := OMA.A211384.prime_increment r (by omega) hr
  have h₁ := mult_eq 2 (r-1)
  rw [hL hk] at h₁
  have h₂ := increasing (show 2*(r-1)<2*r-1 by omega)
  have h₃ := increasing (show 2*(2*r-1)<4*r-1 by omega)
  have h₄ := increasing (show 4*r-1<4*r by omega)
  have h₅ := Nat.mul_le_mul_right (a (2*r-1)) (show 3 ≤ mult 2 (2*r-1) by omega)
  rw [←mult_eq] at h₅
  have h₆ : a (2*r-1)=a (2*(r-1))+1 := by omega
  by_cases hh : a (4*r)=a (4*r-1)+1
  · refine .inr (.inr ⟨by omega,?_,by omega,by omega,hh⟩)
    intro hp
    exact ((Nat.dvd_prime hp).mp (show 2∣4*r by omega)).elim (by omega) (by omega)
  have h₇ : a (4*r-1)=a (2*(2*r-1))+1 := by omega
  have h₈ : ¬3∣r := fun hd => ((Nat.dvd_prime hr).mp hd).elim (by omega) (by omega)
  have h₉ : 3∣2*r-1 ∨ 3∣4*r-1 := by
    rcases (show r=3*(r/3)+1 ∨ r=3*(r/3)+2 by omega) with h|h
    · exact .inr ⟨4*(r/3)+1,by omega⟩
    exact .inl ⟨2*(r/3)+1,by omega⟩
  rcases h₉ with h|h
  · left
    rw [show 2*(r-1)=2*r-1-1 by omega] at h₆
    exact ⟨by omega,fun hp => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega),
      by omega,by omega,h₆⟩
  right;left
  rw [show 2*(2*r-1)=4*r-1-1 by omega] at h₇
  exact ⟨by omega,fun hp => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega),
    by omega,by omega,h₇⟩

theorem third_earlier {r N : ℕ} (hr : r.Prime) (hl : 14≤r)
    (hv : mult 2 (2*r)=2) (hw : 2 < mult 2 (2*r-1))
    (hk : mult 2 r=3) (hN : 4*r<N) : Earlier N := by
  rcases third_descent hr hl hv hw hk with h|h|h
  · exact ⟨_,by omega,h⟩
  · exact ⟨_,by omega,h⟩
  exact ⟨_,hN,h⟩

#print axioms third_descent
#print axioms third_earlier
end A211384Prong
