import A211384WideEndpointGap

/-!
# Rigidity of an unchanged endpoint quotient

If two divisors x≤y of terms in an interval of width X satisfy
x≥X and multiplication by u puts both back in the interval, then
all intermediate divisors must use that same multiplier. At a unit
step, the resulting multiplier divides (X−1)/a(j). When i divides
p+1, it must also divide H+1, hence m in the case A=X^m.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1800000

theorem unique_multiple {A X j i k : ℕ} (hj : X≤j)
    (hi : j∣i) (hk : j∣k)
    (h₀ : A≤ i+X) (h₁ : i<A) (h₂ : A≤k+X) (h₃ : k<A) : i=k := by
  obtain ⟨u,rfl⟩ := hi
  obtain ⟨v,rfl⟩ := hk
  rcases lt_trichotomy u v with h|rfl|h
  · have := Nat.mul_le_mul_left j (show u+1≤v by omega)
    rw [mul_add,mul_one] at this
    omega
  · rfl
  have := Nat.mul_le_mul_left j (show v+1≤u by omega)
  rw [mul_add,mul_one] at this
  omega

def Linear (p i j u : ℕ) : Prop :=
  ∀ n : ℕ, p*j ≤ n → n ≤ p*j+j → a (i*n)=a n*u

private theorem indices {p i j : ℕ} (hp : 3≤p) (hi : p-1=i*j) :
    0< i ∧ 0<j ∧ i*(p*j)=p*(p-1) ∧ i*(p*j+j)=p^2-1 := by
  have h₀ : 0< i*j := by omega
  have h₁ : i*(p*j)=p*(p-1) := by rw [hi];ring
  refine ⟨Nat.pos_of_mul_pos_right h₀,Nat.pos_of_mul_pos_left h₀,h₁,?_⟩
  rw [mul_add,h₁,←hi,Nat.mul_sub,mul_one,sq]
  have := Nat.le_mul_of_pos_left p (show 0<p by omega)
  omega

theorem constant_quotient {p i j : ℕ} (hp : 3≤p) (hi : p-1=i*j)
    (hw : window p=a p)
    (hf : Flat (a (p^2)) (a p) (a (p*j)) (a (p*j+j))) :
    ∃ u : ℕ, 0<u ∧ Linear p i j u := by
  obtain ⟨u,hu,h₁,h₂,_⟩ := hf
  obtain ⟨_,hj,h₃,h₄⟩ := indices hp hi
  refine ⟨u,hu,fun n hl hh => ?_⟩
  have h₅ := SuperGrowth.increasing.monotone (Nat.mul_le_mul_left i hl)
  have h₆ := SuperGrowth.increasing.monotone (Nat.mul_le_mul_left i hh)
  rw [h₃] at h₅
  rw [h₄] at h₆
  have h₇ := SuperGrowth.increasing (show p^2-1<p^2 by
    have : 0<p^2 := by positivity
    omega)
  have h₈ := Nat.mul_le_mul_right u (SuperGrowth.increasing.monotone hl)
  have h₉ := Nat.mul_le_mul_right u (SuperGrowth.increasing.monotone hh)
  unfold window at hw
  exact unique_multiple (A:=a (p^2)) (X:=a p) (SuperGrowth.increasing.monotone ((Nat.le_mul_of_pos_right p hj).trans hl))
    (term_dvd (dvd_mul_left ..)) (dvd_mul_right ..)
    (by omega) (by omega) (by omega) (by omega)

theorem linear_width {p i j u : ℕ} (hp : 3≤p) (hi : p-1=i*j)
    (hw : window p=a p) (hs : a (p^2)=a (p^2-1)+1) (hl : Linear p i j u) :
    (a (p*j+j)-a (p*j))*u=a p-1 ∧ a j*u∣a p-1 := by
  obtain ⟨_,_,h₁,h₂⟩ := indices hp hi
  have h₃ := hl (p*j) le_rfl (by omega)
  have h₄ := hl (p*j+j) (by omega) le_rfl
  rw [h₁] at h₃
  rw [h₂] at h₄
  unfold window at hw
  have he : (a (p*j+j)-a (p*j))*u=a p-1 := by
    rw [Nat.sub_mul,←h₃,←h₄]
    omega
  refine ⟨he,?_⟩
  rw [←he]
  exact mul_dvd_mul (Nat.dvd_sub (term_dvd (dvd_add (dvd_mul_left ..) dvd_rfl))
    (term_dvd (dvd_mul_left ..))) dvd_rfl

theorem linear_top {p i j u : ℕ} (hp : 3≤p) (hi : p-1=i*j)
    (hd : i∣p+1) (hl : Linear p i j u) :
    a (p-1)*u ∣ a (p^2-1) := by
  have h := hl (p*j+j) (by omega) le_rfl
  rw [(indices hp hi).2.2.2] at h
  rw [h]
  refine mul_dvd_mul (term_dvd ?_) dvd_rfl
  rw [hi,show p*j+j=(p+1)*j by ring]
  exact mul_dvd_mul hd dvd_rfl

#print axioms linear_top
end A211384Wide
