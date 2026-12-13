import A211384ABCFineScale
import A211384ABCPellSlope
import A211384BridgeHalf

/-!
# The next term needs factors beyond Y(H+1)

Write E=F+G, Y=KF and P=a(p+1). If P divides sY(H+1), its
distance to Y makes K small. Two quotients with denominator E
then put GK too close to a short rational multiple of H.
-/

namespace A211384ABC
open A211384Bridge Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000000000000

namespace Outer
variable {E F G H K X Y P N s J : ℕ}

theorem ratios (he : E=F+G) (hy : Y=K*F) (hx : X=Y+1)
    (hd : E ∣ P) (ht : P ∣ Y*(X*H+1)) (hs : P ∣ s*Y*(H+1)) :
    E ∣ s*(G*K)*(H+1) ∧ E ∣ s*(G*K)^2 := by
  have h₁ := hd.trans hs
  have h₂ := hd.trans ht
  have h₃ : E ∣ s*Y^2 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left h₂ s)).mp
    rw [show Y*(X*H+1)*s+s*Y^2=s*Y*(H+1)*X by rw [hx];ring]
    exact dvd_mul_of_dvd_left h₁ _
  constructor
  · apply (Nat.dvd_add_right h₁).mp
    rw [show s*Y*(H+1)+s*(G*K)*(H+1)=E*(s*K*(H+1)) by rw [hy,he];ring]
    exact dvd_mul_right ..
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_refl E) (2*s*Y*K))).mp
  rw [show s*(G*K)^2+E*(2*s*Y*K)=s*Y^2+E*(s*E*K^2) by rw [hy,he];ring]
  exact dvd_add h₃ (dvd_mul_right ..)

theorem far (hn : 100≤N) (hn' : N^100000000≤H)
    (he : E=F+G) (hg : 0<G) (hg' : G≤N) (hy : Y=K*F) (hk : 0<K) (hx : X=Y+1)
    (hxl : H^3≤N*X) (hd : E ∣ P) (ht : P ∣ Y*(X*H+1))
    (hp : Y<P) (hp' : P≤Y+J*E) (hj : J≤N) (hs : 0<s) (hs' : s≤N)
    (hsl : ∀ u v m : ℕ, 0<u → u≤ m → 0<v → v≤ m → m^1700≤H →
      u*H+m<v*(G*K) ∨ v*(G*K)+m<u*H) : ¬P ∣ s*Y*(H+1) := by
  intro h
  have hn₀ : 0<N := by omega
  have hH : N≤H := (Nat.le_self_pow (by decide) N).trans hn'
  have hh : 0<H := by omega
  have he₀ : 0<E := by omega
  have h₀ : P ∣ s*(P-Y)*(H+1) := by
    rw [Nat.mul_sub,Nat.sub_mul]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left ..) _) h
  have h₁ : P≤2*N^2*H*E := by
    calc
      _ ≤ s*(P-Y)*(H+1) := Nat.le_of_dvd (by have := Nat.sub_pos_of_lt hp;positivity) h₀
      _ ≤ N*(J*E)*(2*H) := by gcongr <;> omega
      _ ≤ N*(N*E)*(2*H) := by gcongr
      _ = _ := by ring
  have h₂ : H^2≤2*N^3*E := by
    apply Nat.le_of_mul_le_mul_right _ hh
    rw [show H^2*H=H^3 by ring,show 2*N^3*E*H=N*(2*N^2*H*E) by ring]
    exact hxl.trans (Nat.mul_le_mul_left _ ((show X≤P by omega).trans h₁))
  have h₃ : 2*G≤E := by
    have h₄ : N^6≤H := (Nat.pow_le_pow_right hn₀ (by decide)).trans hn'
    by_contra! hc
    have h₅ := Nat.mul_le_mul_left (2*N^3) (show E≤2*N by omega)
    have h₆ : 2*N^3*(2*N)<N^6 := by
      rw [show 2*N^3*(2*N)=N^4*4 by ring,show N^6=N^4*N^2 by ring]
      exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    have h₇ := Nat.le_self_pow (by decide : 2≠0) H
    omega
  have h₄ : K≤4*N^2*H := by
    apply Nat.le_of_mul_le_mul_right _ he₀
    have h₅ := Nat.mul_le_mul_left K (show E≤2*F by omega)
    rw [show K*(2*F)=2*Y by rw [hy];ring] at h₅
    rw [show 4*N^2*H*E=2*(2*N^2*H*E) by ring]
    omega
  have h₅ : G*K≤4*N^3*H := by
    apply (Nat.mul_le_mul hg' h₄).trans
    exact le_of_eq (by ring)
  have h₆ : H+1≤4*N^3*H := by
    have h₇ := Nat.le_mul_of_pos_left H (pow_pos hn₀ 3)
    rw [mul_assoc]
    omega
  have h₇ : s*(G*K)*(4*N^3*H)≤E*N^11 := by
    calc
      _ ≤ N*(4*N^3*H)*(4*N^3*H) := by gcongr
      _ = 16*N^7*H^2 := by ring
      _ ≤ 16*N^7*(2*N^3*E) := by gcongr
      _ = E*N^10*32 := by ring
      _ ≤ E*N^10*N := by gcongr;omega
      _ = _ := by ring
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := ratios he hy hx hd ht h
  rw [show s*(G*K)^2=s*(G*K)*(G*K) by ring] at hu
  have hv₀ := Nat.pos_of_mul_pos_left (show 0<E*v by rw [←hv];positivity)
  have hu₀ := Nat.pos_of_mul_pos_left (show 0<E*u by rw [←hu];positivity)
  have hv₁ : v≤N^11 := by
    apply Nat.le_of_mul_le_mul_left _ he₀
    rw [←hv]
    exact (Nat.mul_le_mul_left _ h₆).trans h₇
  have hu₁ : u≤N^11 := by
    apply Nat.le_of_mul_le_mul_left _ he₀
    rw [←hu]
    exact (Nat.mul_le_mul_left _ h₅).trans h₇
  have hu₂ : u*H+u=v*(G*K) := by
    apply Nat.eq_of_mul_eq_mul_left he₀
    rw [show u*H+u=u*(H+1) by ring,←mul_assoc,←hu,←mul_assoc E,←hv]
    ring
  have h₈ := hsl u v _ hu₀ hu₁ hv₀ hv₁ (by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hn₀ (by decide)).trans hn')
  omega

end Outer

theorem outside_next :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let H := (a (p^2)-X)/(X*Y)
      let P := a (p+1)
      a (p^2) < mass (a (p^2)*a (p^2-1)) (X*Y) 5 ^ 10000000000000 ∨
      ∀ q : ℕ, p+1=2*q →
        (q.Prime ∨ ((a q-a (q-1))^100000000≤H ∧
          ∃ J : ℕ, J^100000000≤H ∧ P≤Y+J*a q)) →
        (∀ s : ℕ, 0<s → s^100000000≤H → ¬P ∣ s*Y*(H+1)) ∧
        H<(P/P.gcd (Y*(H+1)))^100000000 := by
  filter_upwards [uniform_scale,slope_gap,eventually_ge_atTop 20] with p h h₁ hp₀ hp hu X Y H P
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  right
  intro q hpq hq
  obtain ⟨N,D,Q,f,I,c,hn,hn',hmax,_,_,hx,_,hb,hxl,_⟩ := (h hp hu).resolve_left hm
  have hsl := (h₁ q hpq hp hu).resolve_left fun h' => hm
    (h'.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  let G := a q-a (q-1)
  let K := Y/a (q-1)
  have hk : Y=K*a (q-1) := by
    rw [mul_comm K,Nat.mul_div_cancel' (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))]
  have hk₀ : 0<K := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) by
    rw [←hk];exact pos _ (by omega))
  have h₀ := increasing (show q-1<q by omega)
  have h₂ : G≤N ∧ ∃ J : ℕ, J≤N ∧ P≤Y+J*a q := by
    rcases hq with hq|⟨hg,J,hj,hj'⟩
    · have h₃ : a (p+1)≤a p+3*a q := by
        apply le_trans _ (Nat.add_le_add_left (half_pair_modulus hq) (a p))
        rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
      have he := OMA.A211384.prime_increment q (by omega) hq
      unfold G P Y
      exact ⟨by omega,4,by omega,by omega⟩
    exact ⟨hmax _ hg,J,hmax _ hj,hj'⟩
  obtain ⟨hg',J,hj,hj'⟩ := h₂
  have hd : a q ∣ P := term_dvd (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..)
  have ht : P ∣ Y*(X*H+1) := by
    change a (p^2-1)=Y*(X*H+1) at hb
    rw [←hb]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have hs : ∀ s : ℕ, 0<s → s^100000000≤H → ¬P ∣ s*Y*(H+1) := by
    intro s hs hs'
    exact Outer.far hn hn' (show a q=a (q-1)+G by unfold G;omega)
      (by unfold G;omega) hg' hk hk₀ hx hxl hd ht (increasing (by omega)) hj' hj hs (hmax _ hs') hsl
  refine ⟨hs,?_⟩
  have hP : 0<P := pos _ (by omega)
  have hd' := Nat.gcd_dvd_left P (Y*(H+1))
  have hg := Nat.gcd_pos_of_pos_left (Y*(H+1)) hP
  by_contra! h
  apply hs _ (Nat.div_pos (Nat.le_of_dvd hP hd') hg) h
  rw [mul_assoc]
  have h₃ := Nat.mul_dvd_mul_left (P/P.gcd (Y*(H+1))) (Nat.gcd_dvd_right P (Y*(H+1)))
  rwa [Nat.div_mul_cancel hd'] at h₃

#print axioms outside_next
end A211384ABC
