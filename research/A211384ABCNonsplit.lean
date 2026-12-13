import A211384ABCHeight
import A211384BoxCubic

/-!
# An auxiliary equation for the other root

Write T = HK and W = H+1. For U = RH with W² < U ≤ 7H², the
cubic relation reads VU = (T−W)(T²−U). Apply the double-root
identity in the variable T²−W². Although the extra factors T
and T+W need to be counted, the repeated factor (T²−W²)²
still saves a net factor of K².
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2000000

private theorem aux_size {a b U H n : ℕ} (hh : 2 ≤ H)
    (hu : U ≤ 7*H^2) (hab : a+b=U) (hn : n=4*U) :
    (a^a*b^b)^2 * H^n * U ≤ cubicCost H := by
  have h₀ : U ≤ (10*H)^2 := by nlinarith
  have h₁ : a^a*b^b ≤ ((10*H)^2)^U := by
    rw [← hab,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  have h₂ : H^n ≤ (10*H)^n := Nat.pow_le_pow_left (by omega) _
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 2) h₂) h₀).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have : 4 ≤ H^2 := by nlinarith
  omega

private theorem aux_dvd {A H n V U t w x T g a b : ℕ} (hn : n=4*(a+b))
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : U*V=t*x) :
    A*((t*w)^2*g)*(x^a*(T^2)^b)^2 ∣
      (A*H^n*U*V*(T*w*g))^n := by
  rw [mul_assoc (A*H^n) U V,hu]
  have h₀ : 0 < n := by omega
  have h₁ : 2 ≤ n := by omega
  have h₂ : A ∣ (A*H^n)^n := (dvd_mul_right ..).trans (dvd_pow_self _ h₀.ne')
  have h₃ : t^2*x^(a*2) ∣ (t*x)^n := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ h₁) (pow_dvd_pow _ (by omega))
  have h₄ : T^(2*b*2)*w^2*g ∣ (T*w*g)^n := by
    rw [mul_pow,mul_pow]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ h₁))
      (dvd_pow_self _ h₀.ne')
  rw [mul_pow _ (T*w*g),mul_pow (A*H^n)]
  convert Nat.mul_dvd_mul (Nat.mul_dvd_mul h₂ h₃) h₄ using 1
  ring

private theorem aux_growth {K T x n a b : ℕ} (hk : K^2 ≤ x)
    (hx : x ≤ T^2) (ht : K ≤ T) (hn : n=4*(a+b)) :
    K^n ≤ (x^a*(T^2)^b)^2 ∧ (x^a*(T^2)^b)^2 ≤ T^n := by
  have h (y : ℕ) : y^n = ((y^2)^a*(y^2)^b)^2 := by
    rw [← pow_add,← pow_mul,← pow_mul]
    congr 1
    omega
  rw [h K,h T]
  exact ⟨Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hk _)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left ht 2) _)) _,
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)) _⟩

private theorem aux_margin {T W K g : ℕ} (h : W+K ≤ T) :
    T*(T+W)*g*K^2 ≤ ((T-W)*(T+W))^2*g := by
  have h₁ : T*K^2 ≤ (T+W)*(T-W)^2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  calc
    _ = T*K^2*((T+W)*g) := by ring
    _ ≤ (T+W)*(T-W)^2*((T+W)*g) := Nat.mul_le_mul_right _ h₁
    _ = _ := by ring

theorem nonsplit_triple {K H V U : ℕ} (hk : 4 ≤ K) (hh : 2 ≤ H)
    (hl : (H+1)^2 < U) (hu : U ≤ 7*H^2)
    (hv : V*U=(H*K-(H+1))*((H*K)^2-U)) :
    ∃ A B C M N n : ℕ, 0<A ∧ 0<B ∧ A+B=C ∧ A.gcd B≤M ∧ A*B*C ∣ (M*V*N)^n ∧
      0<M ∧ 0<N ∧ 3≤n ∧ n≤32*H^2 ∧ C≤M*K^n ∧ K^n≤C ∧ N*K^2≤C ∧ M≤cubicCost H := by
  let T := H*K
  let W := H+1
  let b := W^2
  let a := U-b
  let x := T^2-U
  let z := T^2-b
  let n := 4*U
  have h₀ : 16*H^2 ≤ T^2 := by
    unfold T
    rw [mul_pow,mul_comm 16]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
  have h₁ : 4*K^2 ≤ T^2 := by
    unfold T
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 2)
  have h₂ : W+K ≤ T := by unfold W T; nlinarith
  have h₃ : 0 < b := by unfold b W; positivity
  have h₄ : b < U := hl
  have h₅ : 0 < a := Nat.sub_pos_of_lt h₄
  have h₆ : a+b = U := Nat.sub_add_cancel h₄.le
  have h₇ : a < x := by unfold x; omega
  have h₈ : x+a = z := by unfold x a z; omega
  have h₉ : z+b = T^2 := by unfold z; omega
  have h₁₀ : z = (T-W)*(T+W) := by
    unfold z b
    rw [Nat.pow_two_sub_pow_two,mul_comm]
  have h₁₁ : n = 4*(a+b) := by rw [h₆]
  let A := (a^a*b^b)^2
  let C := (x^a*(T^2)^b)^2
  let B := C-A
  let M := A*H^n*U
  have ha : 0 < A := by unfold A; positivity
  have hU : 0 < U := by omega
  have hh₀ : 0 < H := by omega
  have hm : 0 < M := by unfold M; positivity
  have hac : A < C := by
    apply Nat.pow_lt_pow_left _ (by decide : 2 ≠ 0)
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left h₇ h₅.ne')
      (Nat.pow_le_pow_left (by omega : b ≤ T^2) b) (pow_pos (by omega : 0 < T^2) _)
  have hb : 0 < B := Nat.sub_pos_of_lt hac
  have he : A+B=C := Nat.add_sub_of_le hac.le
  have hdz : z^2 ∣ B := by
    have h := A211384BoxCubic.d2_mod h₅ h₃ h₈
    rw [h₉] at h
    exact h
  obtain ⟨g,hg⟩ := hdz
  rw [h₁₀] at hg
  have hg₀ := Nat.pos_of_mul_pos_left (show 0 < ((T-W)*(T+W))^2*g by omega)
  have hT : 0 < T := by omega
  have hm₁ : A ≤ M := by
    apply (Nat.le_mul_of_pos_right A (pow_pos hh₀ n)).trans
    exact Nat.le_mul_of_pos_right _ hU
  have hgrowth := aux_growth (show K^2 ≤ x by unfold x; omega)
    (show x ≤ T^2 by unfold x; omega) (show K ≤ T by omega) h₁₁
  refine ⟨A,B,C,M,T*(T+W)*g,n,ha,hb,he,
    (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)).trans hm₁,?_,hm,by positivity,
    by omega,by unfold n; omega,?_,hgrowth.1,?_,aux_size hh hu h₆ rfl⟩
  · rw [hg]
    exact aux_dvd h₁₁ h₅ h₃ (by rw [mul_comm U]; exact hv)
  · apply hgrowth.2.trans
    unfold T
    rw [mul_pow]
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left (H^n) ha).trans (Nat.le_mul_of_pos_right _ hU)
  exact (aux_margin h₂).trans ((hg.symm.le).trans (by omega))

end A211384ABC

#print axioms A211384ABC.nonsplit_triple
