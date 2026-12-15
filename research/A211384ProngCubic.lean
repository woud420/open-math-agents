import A211384ProngTotal

/-!
# An integer scale bound

For N prime crossings in one scaled prime step we obtain N³≤125 p² H².
The cubic estimate follows from L=⌊√(N/21)⌋ for N>125.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem optimize {p N H : ℕ} (hh : 0<H) (hn : N≤p)
    (hb : ∀ L, 0<L → N≤(p/L+1)*H+7*L^2) :
    N^3≤125*p^2*H^2 := by
  by_cases h : N≤125
  · calc
      N^3 = N*N^2*1 := by ring
      _ ≤ 125*p^2*H^2 := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.pow_le_pow_left hn _))
        (Nat.one_le_pow _ _ hh)
  let L := Nat.sqrt (N/21)
  have h₀ : 2≤L := Nat.le_sqrt.mpr (by omega)
  have h₁ : 21*L^2≤N := by
    have := Nat.sqrt_le (N/21)
    rw [sq];unfold L;omega
  have h₂ : N≤48*L^2 := by
    have h₃ := Nat.lt_succ_sqrt' (N/21)
    have h₄ : 21*(L+1)^2≤48*L^2 := by
      nlinarith only [h₀,Nat.mul_le_mul_left L h₀]
    change N/21<(L+1)^2 at h₃
    omega
  have h₃ : 21*L≤p := by
    have := Nat.le_self_pow (by decide : (2:ℕ)≠0) L;omega
  have h₄ : 7*(N*L)≤11*(p*H) := by
    have h₅ := Nat.mul_le_mul_left L (hb L (by omega))
    have h₆ := Nat.mul_le_mul_left L h₁
    have h₇ := Nat.mul_le_mul_right H (Nat.mul_div_le p L)
    have h₈ := Nat.mul_le_mul_right H h₃
    nlinarith only [h₅,h₆,h₇,h₈]
  have h₅ := Nat.mul_le_mul_left (N^2) h₂
  have h₆ := Nat.pow_le_pow_left h₄ 2
  nlinarith only [h₅,h₆,Nat.zero_le (p^2*H^2)]

theorem cubic_pack {p j i s : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hs : s.Prime) (hps : p<s)
    (hl : p*(p-1)≤2*(i*(s-1))) (hr : 2*(i*s)<p^2)
    (S : Finset ℕ) (k : ℕ→ℕ)
    (hS : ∀ t∈S, t.Prime ∧ p<t ∧ t≤2*p ∧ 2∣k t ∧
      2*(i*(s-1))≤k t*t ∧ k t*t<(k t+1)*(t-1) ∧ (k t+1)*(t-1)≤2*(i*s))
    : S.card^3≤125*p^2*(scale p)^2 := by
  have h₀ : S⊆Finset.Icc (p+1) (2*p) := by
    intro t ht
    obtain ⟨_,h₁,h₂,_⟩ := hS t ht
    exact Finset.mem_Icc.mpr ⟨h₁,h₂⟩
  have h₁ := Finset.card_le_card h₀
  rw [Nat.card_Icc] at h₁
  apply optimize (scale_eq hp hp₀ hu).1 (by omega)
  intro L hL
  exact total_pack hp hp₀ hu hj hw hne hs' hs hps hl hr hL S k hS

#print axioms optimize
#print axioms cubic_pack
end A211384Prong
