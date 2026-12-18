import A211384Reflect19EdgeGain

/-!
# Combining the two alignments

At a large semiprime jump just before a unit step, let X=a(p), Y=a(q),
g=gcd(X,Y), j=gcd(X−1,Y−1), k=gcd(X−1,Y). A divisor H of both
X−1 and a(n) is coprime to k and gcd(H,j) divides g+1. Thus jkH
divides (g+1)(X−1). In particular H can be a(s) for s|gcd(p−1,q+1).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k C H J W A B V : ℕ}

private theorem alignment_sign (hx : X=A+1) (hy : Y=B+1) (hv : V=W+1)
    (he : G*W=X*Y) (h₁ : H∣A) (h₂ : H∣B) (h₃ : H∣V) :
    H∣G+1 := by
  have hx' : X ≡ 1 [MOD H] := by rw [hx];simpa using h₁.modEq_zero_nat.add_right 1
  have hy' : Y ≡ 1 [MOD H] := by rw [hy];simpa using h₂.modEq_zero_nat.add_right 1
  have hv' := h₃.modEq_zero_nat.mul_left G
  rw [hv,mul_add,mul_one,he,mul_zero] at hv'
  have h₀ := (((hx'.mul hy').add_right G).symm.trans hv')
  rw [one_mul,add_comm] at h₀
  exact Nat.modEq_zero_iff_dvd.mp h₀

theorem joint_divisor (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (h₁ : H∣a (p-1)) (h₂ : H∣a n) :
    let g := (a p).gcd (a q)
    let j := (a (p-1)).gcd (a (q-1))
    let k := (a (p-1)).gcd (a q)
    H.Coprime k ∧ H.gcd j∣g+1 ∧ k*j*H∣(g+1)*a (p-1) := by
  intro g j k
  obtain ⟨_,_,_,_,_,_,hg,hx,hy⟩ := pair_lcm hn hu h₆ hj hp hq he
  obtain ⟨_,_,_,_,_,_,_,_,h₃⟩ := all_splits hn hu h₆ hj hp hq he
  have h₀ : H.Coprime k :=
    ((show (a n).Coprime (a (n-1)) by rw [hu];simp).of_dvd_left h₂).of_dvd_right
      ((Nat.gcd_dvd_right ..).trans (term_dvd (show q∣n-1 by rw [he];exact dvd_mul_left ..)))
  have h₄ : H.gcd j∣g+1 := alignment_sign hx hy hu hg
    ((Nat.gcd_dvd_right H j).trans (Nat.gcd_dvd_left ..))
    ((Nat.gcd_dvd_right H j).trans (Nat.gcd_dvd_right ..))
    ((Nat.gcd_dvd_left H j).trans h₂)
  refine ⟨h₀,h₄,?_⟩
  have h₅ := Nat.lcm_dvd h₁ h₃
  have h₇ : H.gcd (k*j)∣g+1 := by
    apply Dvd.dvd.trans _ h₄
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((h₀.of_dvd_left (Nat.gcd_dvd_left ..)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right ..))
  have h₈ := Nat.mul_dvd_mul h₇ h₅
  rw [Nat.gcd_mul_lcm,mul_comm H] at h₈
  exact h₈

theorem joint_aligned (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (h₁ : s∣p-1) (h₂ : s∣q+1) :
    let g := (a p).gcd (a q)
    let j := (a (p-1)).gcd (a (q-1))
    let k := (a (p-1)).gcd (a q)
    (a s).Coprime k ∧ (a s).gcd j∣g+1 ∧ k*j*a s∣(g+1)*a (p-1) := by
  have h₀ := Nat.dvd_add (dvd_mul_of_dvd_left h₁ q) h₂
  rw [Nat.sub_mul,one_mul,show p*q-q+(q+1)=n by
    have := Nat.le_mul_of_pos_left q hp.pos;omega] at h₀
  exact joint_divisor hn hu h₆ hj hp hq he (term_dvd h₁) (term_dvd h₀)

end A211384Reflect19
#print axioms A211384Reflect19.joint_divisor
#print axioms A211384Reflect19.joint_aligned
