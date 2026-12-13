import A211384ABCPellData

/-!
# Certifying the seven short roots

The Bézout multipliers specialize the extended Euclidean algorithm
for the cubic and its cofactor over ℚ(B/A). Each identity below is
verified by polynomial normalization over ℤ. For H≥4 the sign
tests reduce to positivity of polynomials in H−4 with nonnegative
coefficients. At H=2,d=1,m=5,α=A the usual cubic has a common
factor with its cofactor, so use (t+3)(t²+t−1) instead.
-/

namespace A211384ABC
set_option maxHeartbeats 3000000

local macro "certificate_sign " H:ident hd:ident : tactic =>
  `(tactic|
    (try unfold cubicR
     try unfold cubicQ
     rcases show $H=2 ∨ $H=3 ∨ 4≤$H by omega with h | h | h
     · rw [h]
       rcases ($hd) with h₁ | h₁ <;> rw [h₁] <;> norm_num <;> omega
     · rw [h]
       rcases ($hd) with h₁ | h₁ <;> rw [h₁] <;> norm_num <;> omega
     obtain ⟨t,ht,hT⟩ : ∃ t : ℤ, 0≤t ∧ $H=t+4 := ⟨$H-4,by omega,by omega⟩
     rw [hT]
     rcases ($hd) with h₁ | h₁ <;> rw [h₁] <;>
       first
       | (apply ne_of_gt; ring_nf; positivity)
       | (apply ne_of_lt; rw [← neg_pos]; ring_nf; positivity)
       | (rw [← sub_pos]; ring_nf; positivity)))

theorem bezout4A (A B : ℤ) (P c : ℤ) :
    let F := orbitCubic (A) (B+2*A) (2*B-A) (B-3*A) P c
    ∃ J M N : ℤ, orbitValue 4 P c A B A=c^2*F*J ∧
      (2*B^2-9*A*B+9*A^2)*c^(2*4-4)=M*F + N*J := by
  dsimp only
  refine ⟨A*P^2+
      B*P*c,
    A*P+
      (2*B-3*A)*c,
    -A*P^2+
      (-2*B+A)*P*c+
      (-4*B+7*A)*c^2,?_,?_⟩
  · norm_num [orbitValue, orbitZ, orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem certificate4A {H d : ℤ} (hh : 2 ≤ H) (hd : d=1 ∨ d=2) :
    let A := H*d^2
    let B := A+d*(H+1)
    OrbitCertificate 4 A B A := by
  intro A B
  refine ⟨A,B+2*A,2*B-A,B-3*A,2*B^2-9*A*B+9*A^2,?_,?_,?_,?_,?_,?_,bezout4A A B⟩
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd

theorem bezout4B (A B : ℤ) (P c : ℤ) :
    let F := orbitCubic (B) (2*B+A) (2*A) (-B+A) P c
    ∃ J M N : ℤ, orbitValue 4 P c A B B=c^2*F*J ∧
      (B^3-6*A*B^2+10*A^2*B-4*A^3)*c^(2*4-4)=M*F + N*J := by
  dsimp only
  refine ⟨B*P^2+
      A*P*c-
      A*c^2,
    -A*B*P+
      (-B^2+3*A*B-A^2)*c,
    A*B*P^2+
      (B^2-A*B+A^2)*P*c+
      (2*B^2-6*A*B+3*A^2)*c^2,?_,?_⟩
  · norm_num [orbitValue, orbitZ, orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem certificate4B {H d : ℤ} (hh : 2 ≤ H) (hd : d=1 ∨ d=2) :
    let A := H*d^2
    let B := A+d*(H+1)
    OrbitCertificate 4 A B B := by
  intro A B
  refine ⟨B,2*B+A,2*A,-B+A,B^3-6*A*B^2+10*A^2*B-4*A^3,?_,?_,?_,?_,?_,?_,bezout4B A B⟩
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd

theorem bezout5A (A B : ℤ) (P c : ℤ) :
    let F := orbitCubic (A) (B) (-A) (-A) P c
    ∃ J M N : ℤ, orbitValue 5 P c A B A=c^2*F*J ∧
      (-2*B^3+15*A*B^2-35*A^2*B+25*A^3)*c^(2*5-4)=M*F + N*J := by
  dsimp only
  refine ⟨A*P^4+
      (B+2*A)*P^3*c+
      (2*B-A)*P^2*c^2-
      2*A*P*c^3+
      (-B+A)*c^4,
    -A^2*P^3+
      (-2*A*B+A^2)*P^2*c+
      (-2*B^2+5*A*B-2*A^2)*P*c^2+
      (-4*B^2+18*A*B-17*A^2)*c^3,
    A^2*P^2+
      (2*A*B-3*A^2)*P*c+
      (2*B^2-9*A*B+8*A^2)*c^2,?_,?_⟩
  · norm_num [orbitValue, orbitZ, orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem certificate5A {H d : ℤ} (hh : 2 ≤ H) (hd : d=1 ∨ d=2)
    (hex : H≠2 ∨ d≠1) :
    let A := H*d^2
    let B := A+d*(H+1)
    OrbitCertificate 5 A B A := by
  intro A B
  refine ⟨A,B,-A,-A,-2*B^3+15*A*B^2-35*A^2*B+25*A^3,?_,?_,?_,?_,?_,?_,bezout5A A B⟩
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd

theorem bezout5B (A B : ℤ) (P c : ℤ) :
    let F := orbitCubic (B) (A) (-B) (0) P c
    ∃ J M N : ℤ, orbitValue 5 P c A B B=c^2*F*J ∧
      (B^4-9*A*B^3+27*A^2*B^2-30*A^3*B+9*A^4)*c^(2*5-4)=M*F + N*J := by
  dsimp only
  refine ⟨B*P^4+
      (2*B+A)*P^3*c+
      (-B+2*A)*P^2*c^2+
      (-2*B-A)*P*c^3+
      (B-3*A)*c^4,
    -A^2*B*P^3+
      (-A*B^2+A^2*B-A^3)*P^2*c+
      (-B^3+4*A*B^2-3*A^2*B+A^3)*P*c^2+
      (-2*B^3+12*A*B^2-18*A^2*B+7*A^3)*c^3,
    A^2*B*P^2+
      (A*B^2-3*A^2*B+A^3)*P*c+
      (B^3-6*A*B^2+9*A^2*B-3*A^3)*c^2,?_,?_⟩
  · norm_num [orbitValue, orbitZ, orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem certificate5B {H d : ℤ} (hh : 2 ≤ H) (hd : d=1 ∨ d=2) :
    let A := H*d^2
    let B := A+d*(H+1)
    OrbitCertificate 5 A B B := by
  intro A B
  refine ⟨B,A,-B,0,B^4-9*A*B^3+27*A^2*B^2-30*A^3*B+9*A^4,?_,?_,?_,?_,?_,?_,bezout5B A B⟩
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd

theorem bezout6A (A B : ℤ) (P c : ℤ) :
    let F := orbitCubic (A) (B+A) (B-A) (-A) P c
    ∃ J M N : ℤ, orbitValue 6 P c A B A=c^2*F*J ∧
      (-4*B^4+26*A*B^3-52*A^2*B^2+32*A^3*B)*c^(2*6-4)=M*F + N*J := by
  dsimp only
  refine ⟨A*P^6+
      (B+A)*P^5*c+
      (B-4*A)*P^4*c^2+
      (-3*B-2*A)*P^3*c^3+
      (-B+4*A)*P^2*c^4+
      (3*B-A)*P*c^5+
      (-B+A)*c^6,
    (-2*A*B^2+5*A^2*B-4*A^3)*P^5+
      (-2*B^3+A*B^2+8*A^2*B-8*A^3)*P^4*c+
      (-4*B^3+18*A*B^2-20*A^2*B+8*A^3)*P^3*c^2+
      (6*B^3-7*A*B^2-14*A^2*B+16*A^3)*P^2*c^3+
      (8*B^3-32*A*B^2+26*A^2*B)*P*c^4+
      (-10*B^3+35*A*B^2-31*A^2*B+4*A^3)*c^5,
    (2*A*B^2-5*A^2*B+4*A^3)*P^2+
      (2*B^3-A*B^2-8*A^2*B+8*A^3)*P*c+
      (4*B^3-12*A*B^2+5*A^2*B+4*A^3)*c^2,?_,?_⟩
  · norm_num [orbitValue, orbitZ, orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem certificate6A {H d : ℤ} (hh : 2 ≤ H) (hd : d=1 ∨ d=2) :
    let A := H*d^2
    let B := A+d*(H+1)
    OrbitCertificate 6 A B A := by
  intro A B
  refine ⟨A,B+A,B-A,-A,-4*B^4+26*A*B^3-52*A^2*B^2+32*A^3*B,?_,?_,?_,?_,?_,?_,bezout6A A B⟩
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd

theorem bezout6B (A B : ℤ) (P c : ℤ) :
    let F := orbitCubic (B) (B+A) (-2*B+A) (-B-A) P c
    ∃ J M N : ℤ, orbitValue 6 P c A B B=c^2*F*J ∧
      (-B^4+7*A*B^3-13*A^2*B^2+5*A^3*B)*c^(2*6-4)=M*F + N*J := by
  dsimp only
  refine ⟨B*P^6+
      (B+A)*P^5*c+
      (-3*B+A)*P^4*c^2+
      (-2*B-2*A)*P^3*c^3+
      (3*B-2*A)*P^2*c^4+
      B*P*c^5+
      (-B+A)*c^6,
    (B^3-4*A*B^2+2*A^2*B)*P^5+
      (B^3-2*A*B^2-3*A^2*B+2*A^3)*P^4*c+
      (-2*B^3+10*A*B^2-7*A^2*B+A^3)*P^3*c^2+
      (-B^3+2*A*B^2+3*A^2*B-2*A^3)*P^2*c^3+
      (2*B^3-11*A*B^2+11*A^2*B-3*A^3)*P*c^4+
      (2*A^2*B-A^3)*c^5,
    (-B^3+4*A*B^2-2*A^2*B)*P^2+
      (-B^3+2*A*B^2+3*A^2*B-2*A^3)*P*c+
      (B^3-6*A*B^2+5*A^2*B-A^3)*c^2,?_,?_⟩
  · norm_num [orbitValue, orbitZ, orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem certificate6B {H d : ℤ} (hh : 2 ≤ H) (hd : d=1 ∨ d=2) :
    let A := H*d^2
    let B := A+d*(H+1)
    OrbitCertificate 6 A B B := by
  intro A B
  refine ⟨B,B+A,-2*B+A,-B-A,-B^4+7*A*B^3-13*A^2*B^2+5*A^3*B,?_,?_,?_,?_,?_,?_,bezout6B A B⟩
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd

theorem bezout7B (A B : ℤ) (P c : ℤ) :
    let F := orbitCubic (B) (A) (-2*B) (-A) P c
    ∃ J M N : ℤ, orbitValue 7 P c A B B=c^2*F*J ∧
      (-B^5+9*A*B^4-26*A^2*B^3+27*A^3*B^2-8*A^4*B)*c^(2*7-4)=M*F + N*J := by
  dsimp only
  refine ⟨B*P^8+
      (2*B+A)*P^7*c+
      (-4*B+2*A)*P^6*c^2+
      (-8*B-3*A)*P^5*c^3+
      (5*B-6*A)*P^4*c^4+
      (10*B+2*A)*P^3*c^5+
      (-B+3*A)*P^2*c^6-
      4*B*P*c^7+
      (-B+A)*c^8,
    (B^4-6*A*B^3+9*A^2*B^2-3*A^3*B)*P^7+
      (2*B^4-10*A*B^3+9*A^2*B^2+4*A^3*B-3*A^4)*P^6*c+
      (-3*B^4+22*A*B^3-43*A^2*B^2+26*A^3*B-5*A^4)*P^5*c^2+
      (-6*B^4+32*A*B^3-32*A^2*B^2-8*A^3*B+8*A^4)*P^4*c^3+
      (3*B^4-26*A*B^3+59*A^2*B^2-43*A^3*B+10*A^4)*P^3*c^4+
      (6*B^4-35*A*B^3+43*A^2*B^2-5*A^3*B-4*A^4)*P^2*c^5+
      (A*B^3+A^2*B^2-7*A^3*B+3*A^4)*P*c^6+
      (-2*B^4+13*A*B^3-20*A^2*B^2+9*A^3*B-A^4)*c^7,
    (-B^4+6*A*B^3-9*A^2*B^2+3*A^3*B)*P^2+
      (-2*A*B^3+9*A^2*B^2-10*A^3*B+3*A^4)*P*c+
      (B^4-6*A*B^3+7*A^2*B^2-A^4)*c^2,?_,?_⟩
  · norm_num [orbitValue, orbitZ, orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem certificate7B {H d : ℤ} (hh : 2 ≤ H) (hd : d=1 ∨ d=2) :
    let A := H*d^2
    let B := A+d*(H+1)
    OrbitCertificate 7 A B B := by
  intro A B
  refine ⟨B,A,-2*B,-A,-B^5+9*A*B^4-26*A^2*B^3+27*A^3*B^2-8*A^4*B,?_,?_,?_,?_,?_,?_,bezout7B A B⟩
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]
    rcases hd with rfl | rfl <;> nlinarith
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd
  · dsimp [B,A]; certificate_sign H hd

theorem certificate5Special : OrbitCertificate 5 2 5 2 := by
  refine ⟨1,4,2,-3,625,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try solve | norm_num [cubicQ,cubicR]
  intro P c
  refine ⟨4*P^4+12*P^3*c+P^2*c^2-6*P*c^3-2*c^4,
    80*P^3+500*P^2*c+520*P*c^2-55*c^3,
    -20*P^2-145*P*c-230*c^2,?_,?_⟩
  · norm_num [orbitValue,orbitZ,orbitCubic]
    ring
  unfold orbitCubic
  ring

theorem short_certificate {m A B α H d : ℕ}
    (hh : 2≤H) (hd : 0<d) (hd' : d≤2) (ha : A=H*d^2) (hb : B=A+d*(H+1))
    (hm : 4 ≤ m) (hα : (α=A ∧ m≤6) ∨ (α=B ∧ m≤7)) :
    OrbitCertificate m A B α := by
  have hh' : (2:ℤ)≤H := by exact_mod_cast hh
  have hd₀ : (d:ℤ)=1 ∨ (d:ℤ)=2 := by omega
  rcases hα with ⟨rfl,hm'⟩|⟨rfl,hm'⟩ <;> rw [hb,ha] <;> push_cast
  · interval_cases m
    · exact certificate4A hh' hd₀
    · by_cases h : (H:ℤ)≠2 ∨ (d:ℤ)≠1
      · exact certificate5A hh' hd₀ h
      rw [show H=2 by omega, show d=1 by omega]
      norm_num
      exact certificate5Special
    exact certificate6A hh' hd₀
  interval_cases m
  · exact certificate4B hh' hd₀
  · exact certificate5B hh' hd₀
  · exact certificate6B hh' hd₀
  exact certificate7B hh' hd₀

end A211384ABC

#print axioms A211384ABC.short_certificate
