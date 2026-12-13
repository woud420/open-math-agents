import A211384BoxHalfStep

/-!
# Iterating the half-index descent

Take p=2q−1 with p,q prime, E=a(q), K=(a(p)−1)/(E−1), a(p+1)=LE,
L=K+d and c=Hd, A=Hd², B=Hd²+d(H+1). Put R=K(HK−H−1)/E.
The half-index relation PL=AE+R−A−B gives a linear recurrence
starting from L,R. Consecutive terms obey the exact identity

    xᵢxᵢ₊₂=(xᵢ₊₁−A cⁱ)(xᵢ₊₁−B cⁱ).

For each n, either this product vanishes by step n−1 or
E^(n+1) < H^(n+1) K^(n+2), provided E is large in terms of H and n.
-/

namespace A211384BoxHalf
open Filter SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2000000

def x (L R P A B c : ℤ) : ℕ → ℤ
  | 0 => L
  | 1 => R
  | i+2 => P*x L R P A B c (i+1) - c^2*x L R P A B c i + (A+B)*c^(i+1)

variable {L R P A B c : ℤ}

private theorem first_pair {E H K d : ℤ}
    (hd : L=K+d) (hR : E*R + K*(H+1)=H*K^2)
    (hP : P*L=H*d^2*E+R-2*H*d^2-d*(H+1)) :
    L*(P*R-(H*d)^2*L+(H*d^2+(H*d^2+d*(H+1)))*(H*d))=
    (R-H*d^2)*(R-(H*d^2+d*(H+1))) := by
  linear_combination R*hP + H*d^2*hR +
    (-H^2*d^2*(L+K+d)+(H*d^2+(H*d^2+d*(H+1)))*(H*d))*hd

theorem invariant (h : L*(P*R-c^2*L+(A+B)*c)=(R-A)*(R-B)) (i : ℕ) :
    x L R P A B c i * x L R P A B c (i+2) =
      (x L R P A B c (i+1)-A*c^i)*(x L R P A B c (i+1)-B*c^i) := by
  induction i with
  | zero => simpa [x] using h
  | succ i ih =>
    have h₁ : x L R P A B c (i+2)=P*x L R P A B c (i+1)-c^2*x L R P A B c i+
        (A+B)*c^(i+1) := by rw [x]
    rw [x,pow_succ c (i+1),pow_succ c i]
    rw [pow_succ c i] at h₁
    linear_combination c^2*ih - x L R P A B c (i+2)*h₁


private theorem local_step {X Y Z a b t : ℤ} (hX : 0 < X) (hY : 0 < Y)
    (h₁ : X*Z=(Y-a)*(Y-b)) (h₂ : Z=P*Y-c^2*X+t)
    (ha : 0 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t)
    (hP : (1+c^2)*b^2 < P) (hn : (Y-a)*(Y-b) ≠ 0) :
    0 < Z ∧ X*Z ≤ Y^2 := by
  have h : b < Y := by
    by_contra! h
    have hu : |(Y-a)*(Y-b)| ≤ b^2 := by
      rw [abs_mul, sq b]
      have h₃ : |Y-a| ≤ b := by rw [abs_le]; omega
      have h₄ : |Y-b| ≤ b := by rw [abs_le]; omega
      exact mul_le_mul h₃ h₄ (abs_nonneg _) (by omega)
    rw [← h₁,abs_mul,abs_of_pos hX] at hu
    have hz : Z ≠ 0 := by rw [← h₁] at hn; exact right_ne_zero_of_mul hn
    have hz₁ : 1 ≤ |Z| := by have := abs_pos.mpr hz; omega
    have h₃ : X ≤ b^2 := (le_mul_of_one_le_right hX.le hz₁).trans hu
    have h₄ : Z ≤ b^2 := (le_abs_self Z).trans
      ((le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ X)).trans hu)
    have hp : 0 ≤ P := (show 0 ≤ (1+c^2)*b^2 by positivity).trans hP.le
    have h₅ := le_mul_of_one_le_right hp (by omega : 1 ≤ Y)
    nlinarith only [hP,h₂,h₄,h₅,ht,mul_le_mul_of_nonneg_left h₃ (sq_nonneg c)]
  have hZ : 0 < X*Z := by rw [h₁]; exact mul_pos (by omega) (by omega)
  refine ⟨pos_of_mul_pos_right hZ hX.le,?_⟩
  rw [h₁,sq Y]
  exact mul_le_mul (by omega) (by omega) (by omega) hY.le

theorem chain {n : ℕ}
    (h : L*(P*R-c^2*L+(A+B)*c)=(R-A)*(R-B)) (hL : 0<L) (hR : 0<R)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : A ≤ B)
    (hP : (1+c^2)*(B*(c+1)^n)^2 < P)
    (hn : ∀ i : ℕ, i<n →
      (x L R P A B c (i+1)-A*c^i)*(x L R P A B c (i+1)-B*c^i) ≠ 0) :
    L^n ≤ R^(n+1) := by
  have hh (i : ℕ) (hi : i ≤ n) :
      0 < x L R P A B c i ∧ 0 < x L R P A B c (i+1) ∧
      L*x L R P A B c (i+1) ≤ R*x L R P A B c i ∧
      L^i*x L R P A B c (i+1) ≤ R^(i+1) := by
    induction i with
    | zero => simp [x,hL,hR,mul_comm]
    | succ i ih =>
      obtain ⟨hX,hY,hxy,hxy'⟩ := ih (by omega)
      have hb : 0 ≤ B := by omega
      have hp : (1+c^2)*(B*c^i)^2 < P := by
        have ht : c^i ≤ (c+1)^n := by
          exact (pow_le_pow_left₀ hc (by omega : c≤c+1) i).trans
            (pow_le_pow_right₀ (by omega : 1≤c+1) (by omega : i ≤ n))
        exact lt_of_le_of_lt (by gcongr) hP
      obtain ⟨hZ,hz⟩ := local_step (t:=(A+B)*c^(i+1)) hX hY (invariant h i)
        (by rw [x]) (by positivity) (by gcongr) (by positivity) hp (hn i hi)
      have hyz : L*x L R P A B c (i+2) ≤ R*x L R P A B c (i+1) := by
        apply le_of_mul_le_mul_left _ hX
        nlinarith only [mul_le_mul_of_nonneg_left hz hL.le,
          mul_le_mul_of_nonneg_right hxy hY.le]
      refine ⟨hY,hZ,hyz,?_⟩
      rw [pow_succ L i,pow_succ' R (i+1)]
      nlinarith only [mul_le_mul_of_nonneg_left hyz (pow_nonneg hL.le i),
        mul_le_mul_of_nonneg_left hxy' hR.le]
  obtain ⟨_,hY,_,hy⟩ := hh n le_rfl
  exact (le_mul_of_one_le_right (pow_nonneg hL.le n) (by omega : 1 ≤ x L R P A B c (n+1))).trans hy


def cutoff (H n : ℕ) : ℕ := (1+(2*H)^2)*(7*H*(2*H+1)^n)^2

def ChainRoot (E K L H n : ℕ) : Prop :=
  ∃ d R : ℕ, 0 < d ∧ d ≤ 2 ∧ L=K+d ∧ 0 < R ∧ E*R + K*(H+1)=H*K^2 ∧
    ∃ P : ℤ, (cutoff H n : ℤ) < P ∧
      P*L=(H:ℤ)*d^2*E+R-2*H*d^2-d*(H+1) ∧
      ∃ i : ℕ, i < n ∧
        let A := (H:ℤ)*d^2
        let B := A+d*(H+1)
        let c := (H:ℤ)*d
        let t := x L R P A B c (i+1)
        t=A*c^i ∨ t=B*c^i

private theorem cutoff_le {H d n : ℕ} (hh : 2 ≤ H) (hd : d ≤ 2) :
    (1+((H:ℤ)*d)^2)*(((H:ℤ)*d^2+d*(H+1))*(H*d+1)^n)^2 ≤ (cutoff H n:ℤ) := by
  have h₀ : H*d ≤ 2*H := by rw [mul_comm]; gcongr
  have h₁ : H*d^2 + d*(H+1) ≤ 7*H := by
    have ha := Nat.mul_le_mul_left H (Nat.pow_le_pow_left hd 2)
    have hb := Nat.mul_le_mul_right (H+1) hd
    norm_num at ha
    omega
  unfold cutoff
  exact_mod_cast (show (1+(H*d)^2)*((H*d^2+d*(H+1))*(H*d+1)^n)^2 ≤
      (1+(2*H)^2)*(7*H*(2*H+1)^n)^2 by gcongr)

private theorem small_P {E K L H R d n : ℕ} {P : ℤ}
    (hk : 2 ≤ K) (hh : 2 ≤ H) (hd : L=K+d) (hd₀ : 0 < d) (hd₁ : d ≤ 2)
    (hP : P*L=(H:ℤ)*d^2*E+R-2*H*d^2-d*(H+1)) (hp : P ≤ cutoff H n) :
    E ≤ (2*cutoff H n+11*H)*K := by
  have h₀ : E ≤ H*d^2*E := Nat.le_mul_of_pos_left _ (by positivity)
  have h₁ : 2*H*d^2+d*(H+1) ≤ 11*H := by
    have ha := Nat.mul_le_mul_left (2*H) (Nat.pow_le_pow_left hd₁ 2)
    have hb := Nat.mul_le_mul_right (H+1) hd₁
    norm_num at ha
    omega
  have h₂ : H*d^2*E + R ≤ cutoff H n*L+(2*H*d^2+d*(H+1)) := by
    have hpp := mul_le_mul_of_nonneg_right hp (Int.natCast_nonneg L)
    rw [hP] at hpp
    exact_mod_cast (show (H:ℤ)*d^2*E+R ≤ cutoff H n*L+(2*H*d^2+d*(H+1)) by linarith)
  have h₃ := Nat.mul_le_mul_left (cutoff H n) (show L ≤ 2*K by omega)
  rw [add_mul]
  nlinarith only [h₀,h₁,h₂,h₃,Nat.zero_le R,Nat.le_mul_of_pos_right H (show 0<K by omega)]

private theorem small_E {E K H n M : ℕ} (hh : 2 ≤ H)
    (he : M^(n+2)<E) (h : E ≤ M*K) : E^(n+1) < H^(n+1)*K^(n+2) := by
  have hk : M^(n+1) < K := by
    rw [show n+2=n+1+1 by omega,pow_succ'] at he
    exact Nat.lt_of_mul_lt_mul_left (he.trans_le h)
  calc
    _ ≤ (M*K)^(n+1) := Nat.pow_le_pow_left h _
    _ = M^(n+1)*K^(n+1) := mul_pow ..
    _ < K*K^(n+1) := Nat.mul_lt_mul_of_pos_right hk (pow_pos (by omega) _)
    _ ≤ _ := by
      rw [← pow_succ']
      exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem large_R {E K L H R n : ℕ} (hk : 2 ≤ K)
    (hR : E*R+K*(H+1)=H*K^2) (hl : K ≤ L) (h : L^n ≤ R^(n+1)) :
    E^(n+1)<H^(n+1)*K^(n+2) := by
  have hp : 0 < K*(H+1) := by positivity
  apply Nat.lt_of_mul_lt_mul_right (a:=K^n)
  calc
    _ ≤ E^(n+1)*R^(n+1) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl n).trans h)
    _ = (E*R)^(n+1) := (mul_pow ..).symm
    _ < (H*K^2)^(n+1) := Nat.pow_lt_pow_left (by omega) (by omega)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc,← pow_add,show 2*(n+1)=n+2+n by omega]



theorem iterate {E F X K L H R d n : ℕ}
    (hE : E=F+1) (hX : X=K*F+1) (hk : 2 ≤ K) (hh : 2 ≤ H)
    (hdiv : L*E ∣ K*F*(X*H+1))
    (hR : E*R+K*(H+1)=H*K^2) (hr : 0<R)
    (hd : L=K+d) (hd₁ : d ≤ 2)
    (he : (2*cutoff H n+11*H)^(n+2) < E) :
    E^(n+1) < H^(n+1)*K^(n+2) ∨ ChainRoot E K L H n := by
  obtain ⟨P,hP⟩ := relation hE hX hdiv hR hd
  by_cases hd₀ : d=0
  · have h₀ : P*L=R := by simpa [hd₀] using hP
    have h₁ : (L:ℤ) ∣ R := ⟨P,h₀.symm.trans (mul_comm ..)⟩
    have h₂ : L ∣ R := by exact_mod_cast h₁
    have h₃ := Nat.le_of_dvd hr h₂
    exact .inl (large_R hk hR (by omega)
      ((Nat.pow_le_pow_left h₃ _).trans (Nat.pow_le_pow_right hr (by omega))))
  by_cases hp : P ≤ cutoff H n
  · exact .inl (small_E hh he (small_P hk hh hd (by omega) hd₁ hP hp))
  by_cases hz : ChainRoot E K L H n
  · exact .inr hz
  have h₁ : (L:ℤ)=K+d := by exact_mod_cast hd
  have h₂ : (E:ℤ)*R+K*(H+1)=H*K^2 := by exact_mod_cast hR
  have h₃ := first_pair h₁ h₂ hP
  have hp₁ := lt_of_le_of_lt (cutoff_le (n:=n) hh hd₁) (lt_of_not_ge hp)
  refine .inl (large_R (L:=L) hk hR (by omega) ?_)
  suffices h : (L:ℤ)^n ≤ (R:ℤ)^(n+1) by exact_mod_cast h
  apply chain h₃ (by omega) (by omega) (by positivity) (by positivity)
    (by exact le_add_of_nonneg_right (by positivity)) hp₁
  intro i hi hz'
  apply hz
  refine ⟨d,R,by omega,hd₁,hd,hr,hR,P,by omega,hP,i,hi,?_⟩
  exact (mul_eq_zero.mp hz').imp sub_eq_zero.mp sub_eq_zero.mp

theorem step {q p K L H n : ℕ} (hpq : p+1=2*q) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (hp : p.Prime) (hK : a (p-1) = K*a (q-1)) (hL : a (p+1) = L*a q)
    (hH : 2 ≤ H) (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (he : (2*cutoff H n+11*H)^(n+2) < a q) :
    (a q)^(n+1) < H^(n+1)*K^(n+2) ∨ ChainRoot (a q) K L H n := by
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  have h₂ : a p = K*a (q-1)+1 := by rw [OMA.A211384.prime_increment p (by omega) hp,hK]
  have h₃ : 2 ≤ K := by
    have h₆ := increasing (show q-1<p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  by_cases h : a q ≤ K
  · refine .inl ((Nat.pow_le_pow_left h (n+1)).trans_lt ?_)
    have ht := Nat.pow_lt_pow_right (show 1 < K by omega) (Nat.lt_succ_self (n+1))
    exact ht.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hdiv : L*a q ∣ K*a (q-1)*(a p*H+1) := by
    rw [← hK,← hb,← hL]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  obtain ⟨R,hr,hR⟩ := A211384BoxHalf.first h₁ h₂ h₃ hH hdiv
  obtain ⟨hl,hu⟩ := narrow hpq hq hq₀ hp hK hL (by omega)
  exact iterate h₁ h₂ h₃ hH hdiv hR hr (Nat.add_sub_of_le hl).symm (by omega) he


private theorem cost (H n t : ℕ) (hh : H ≤ t) (ht : 2 ≤ t) :
    2*cutoff H n + 11*H ≤ t^(16+6*n) := by
  have h₂ : 2*H+1 ≤ t^3 := by
    have := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 2≤3)
    nlinarith
  have h₃ : 1+(2*H)^2 ≤ t^6 := by
    rw [show 6=3*2 by decide,pow_mul]
    nlinarith only [Nat.pow_le_pow_left h₂ 2,Nat.zero_le H]
  have h₄ : 7*H ≤ t^4 := by
    have h₅ := Nat.pow_le_pow_left ht 3
    rw [pow_succ]
    exact Nat.mul_le_mul (by omega) hh
  have h₅ : 11*H ≤ t^5 := by
    have h₆ := Nat.pow_le_pow_left ht 4
    rw [pow_succ]
    exact Nat.mul_le_mul (by omega) hh
  have h₆ : cutoff H n ≤ t^(14+6*n) := by
    have hx := Nat.pow_le_pow_left (Nat.mul_le_mul h₄ (Nat.pow_le_pow_left h₂ n)) 2
    refine (Nat.mul_le_mul h₃ hx).trans ?_
    rw [← pow_mul,← pow_add,← pow_mul,← pow_add,show 6+(4+3*n)*2=14+6*n by omega]
  have h₇ := h₅.trans (Nat.pow_le_pow_right (show 0<t by omega) (by omega : 5≤14+6*n))
  rw [show 16+6*n=2+(14+6*n) by omega,pow_add]
  exact (show 2*cutoff H n+11*H ≤ 3*t^(14+6*n) by omega).trans
    (Nat.mul_le_mul_right _ (show 3 ≤ t^2 by nlinarith))

theorem eventual_chain (D n : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p-1) = K*a (q-1) → a (p+1) = L*a q → 2 ≤ H → H ≤ p^D →
      a (p^2-1) = a (p-1)*(a p*H+1) →
      (a q)^(n+1) < H^(n+1)*K^(n+2) ∨ ChainRoot (a q) K L H n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial ((2*D)*(16+6*n)*(n+2)))
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop 6]
    with p hn hp' q K L H hpq hq hp hK hL hH hH' hb
  have h₁ := hN q (by omega)
  apply step hpq hq (by omega) hp hK hL hH hb
  have h₂ : p ≤ q^2 := by nlinarith
  have h₃ := hH'.trans (Nat.pow_le_pow_left h₂ D)
  rw [← pow_mul] at h₃
  rw [pow_mul,pow_mul q (2*D)] at h₁
  exact (Nat.pow_le_pow_left (cost H n _ h₃ (hH.trans h₃)) _).trans_lt h₁

end A211384BoxHalf
