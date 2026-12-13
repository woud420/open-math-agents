import A211384BoxPellEval
import A211384ABCPellSplitSizes

/-!
# Pell factors on the terminal orbits of half-index descent

Scale the two Chebyshev expressions U_j(t) and U_{j+1}(t)+U_j(t),
where t=P/c, to integers. Their alternating recurrence uses 1 and P+2c
as coefficients. It controls both types of terminal roots.
-/
namespace A211384BoxPell
set_option maxHeartbeats 2200000

variable {P c A B α β u v r s Q E L d V : ℤ}

theorem positive (hc : 2 ≤ c) (hp : 8*c ≤ P) (i : ℕ) :
    0 ≤ f P c i ∧ 0 < f P c (i+1) ∧
      2*c*f P c i ≤ coeff P c i * f P c (i+1) := by
  induction i with
  | zero => simp [f,coeff]
  | succ i ih =>
    obtain ⟨hr,hs,hh⟩ := ih
    have hu : 0 < coeff P c i := by rcases pair P c i with h|h <;> omega
    have hv : 0 < coeff P c (i+1) := by rcases pair P c i with h|h <;> omega
    rw [f]
    have ht := mul_pos hu hs
    have hm := mul_le_mul_of_nonneg_left hh hv.le
    have hh₁ := congrArg (· * f P c (i+1)) (mul_pair P c i)
    refine ⟨hs.le,by linarith only [ht,hh],?_⟩
    nlinarith only [hm,hh₁,mul_le_mul_of_nonneg_right hp hs.le,mul_pos (by omega : 0<c) hs]

theorem norm_id (P c : ℤ) (i : ℕ) :
    let u := coeff P c (i+1)
    let v := coeff P c i
    let r := f P c i
    let s := f P c (i+1)
    c^i = c*u*r^2-(P+2*c)*r*s+v*s^2 := by
  dsimp
  induction i with
  | zero => simp [f,coeff]
  | succ i ih =>
    rw [f,coeff,pow_succ,ih]
    rw [← mul_pair P c i]
    ring

private theorem orbit_step (h : u*v=P+2*c)
    (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2) :
    (v*s-c*r)*(α*u*(v*s-c*r)+c*(β-α)*s) =
      P*s*(α*v*s+c*(β-α)*r)-c^2*r*(β*u*r+(α-β)*s)+(α+β)*c*Q := by
  rw [hQ]
  linear_combination s*(α*v*s-2*α*c*r)*h

theorem orbit {z : ℕ → ℤ}
    (h₀ : z 0=0) (h₁ : z 1=c*α)
    (hz : ∀ i : ℕ, z (i+2)=P*z (i+1)-c^2*z i+(α+β)*c^(i+2)) (i : ℕ) :
    let u := coeff P c (i+1)
    let v := coeff P c i
    let r := f P c i
    let s := f P c (i+1)
    z (i+1)=c*s*(α*v*s+c*(β-α)*r) ∧ z i=c*r*(β*u*r+(α-β)*s) := by
  dsimp
  induction i with
  | zero => simp [f,coeff,h₀,h₁]
  | succ i ih =>
    rw [f,coeff,hz i,ih.1,ih.2]
    constructor
    · have hh := orbit_step (α:=α) (β:=β) ((mul_comm ..).trans (mul_pair P c i)) (norm_id P c i)
      rw [pow_add c i 2]
      linear_combination -c*hh
    ring

variable {F J : ℤ}

theorem pell₁ (h : u*v=P+2*c) (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2) :
    (P^2-4*c^2)*s^2+4*c*u*Q=((P+2*c)*s-2*c*u*r)^2 := by
  rw [hQ]
  linear_combination 4*c*s^2*h

private theorem pell₂ (h : u*v=P+2*c) (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2)
    (hF : F=B*v*s-c*(B-A)*r) :
    (P^2-4*c^2)*F^2+4*c*((A^2+B^2)*c+A*B*P)*v*Q=
    ((P*B+2*c*A)*v*s-c*(P+2*c)*(A+B)*r)^2 := by
  rw [hF,hQ]
  linear_combination 4*c^2*((A^2+B^2)*c+A*B*P)*r^2*h

theorem product₁_scaled (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2)
    (he : E*Q=s*(A*v*s+c*(B-A)*r))
    (hl : c*L*Q=c*r*(B*u*r+(A-B)*s))
    (hv : A*(d*V+c*L+E)=c*L*E+A*B) :
    ∃ J : ℤ, A*d*Q^2*V=s*J ∧ ∀ g : ℤ, g∣s → g∣J →
        g∣B^2*v*Q^2*(A*P+3*c*A-c*B) := by
  let T := B*u*r+(A-B)*s
  let R := A*v*s+c*(B-A)*r
  let J := R*(c*r*T-A*Q)-A*Q*((B*(P+2*c)+c*(A-B))*r-B*v*s)
  have hJ : A*d*Q^2*V=s*J := by
    have h₁ : B*Q-c*L*Q=s*(B*v*s-(B*(P+2*c)+c*(A-B))*r) := by
      linear_combination B*hQ-hl
    change E*Q=s*R at he
    change c*L*Q=c*r*T at hl
    unfold J
    linear_combination Q^2*hv+(c*L-A)*Q*he+s*R*hl+A*Q*h₁
  have hR : J = -r*Q*B*(A*P+3*c*A-c*B)+ s*
      (A*v*(2*B*Q-A*Q) + R*((B*(P+2*c)+c*(A-B))*r-B*v*s)) := by
    have ht : c*r*T = B*Q+s*((B*(P+2*c)+c*(A-B))*r-B*v*s) := by
      unfold T
      linear_combination -B*hQ
    unfold J
    rw [ht]
    unfold R
    ring
  refine ⟨J,hJ,?_⟩
  intro g hg hj
  have h₁ : g∣ -r*Q*B*(A*P+3*c*A-c*B) := by
    rw [hR] at hj
    exact (dvd_add_left (dvd_mul_of_dvd_left hg _)).mp hj
  have h₂ : g∣ Q-c*u*r^2 := by
    rw [hQ,show c*u*r^2-(P+2*c)*r*s+v*s^2-c*u*r^2=s*(v*s-(P+2*c)*r) by ring]
    exact dvd_mul_of_dvd_left hg _
  let δ := A*P+3*c*A-c*B
  have h₃ := (dvd_add (dvd_mul_of_dvd_right h₁ (-B*v*c*u*r))
    (dvd_mul_of_dvd_right h₂ (B^2*v*Q*δ)))
  unfold δ at h₃
  convert h₃ using 1
  ring

theorem product₁ (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2)
    (he : A*E*Q=s*(A*v*s+c*(B-A)*r))
    (hl : c*L*Q=c*r*(B*u*r+(A-B)*s))
    (hv : d*V+c*L+A*E=c*L*E+B) :
    ∃ J : ℤ, A*d*Q^2*V=s*J ∧ ∀ g : ℤ, g∣s → g∣J →
        g∣B^2*v*Q^2*(A*P+3*c*A-c*B) := by
  exact product₁_scaled (E:=A*E) hQ he hl (by linear_combination A*hv)

private theorem product₂ (h : u*v=P+2*c) (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2)
    (hF : F=B*v*s-c*(B-A)*r)
    (he : A*E*Q=s*F)
    (hl : c*L*Q=c*r*(A*u*r+(B-A)*s))
    (hv : d*V+c*L+A*E=c*L*E+B) :
    ∃ J : ℤ, A*d*Q^2*V=F*J ∧ ∀ g : ℤ, g∣F → g∣J →
        g∣B^2*v*Q^2*(A*P+3*c*A-c*B) := by
  let T := u*r-s
  let J := s*(c*L*Q-A*Q)-A*Q*T
  have ht : c*L*Q=B*Q+F*T := by
    unfold T
    rw [hl,hQ,hF]
    linear_combination -B*r*s*h
  have hJ : A*d*Q^2*V=F*J := by
    unfold J
    linear_combination A*Q^2*hv+(c*L-A)*Q*he-A*Q*ht
  let δ := A*P+3*c*A-c*B
  have hR : v*J = -r*Q*δ + F*(v*s*T+Q) := by
    unfold J
    rw [ht]
    unfold δ T
    linear_combination -Q*hF-Q*A*r*h
  refine ⟨J,hJ,?_⟩
  intro g hg hj
  have h₁ : g∣ -r*Q*δ :=
    (dvd_add_left (dvd_mul_of_dvd_left hg _)).mp (by
      rw [←hR]
      exact dvd_mul_of_dvd_right hj _)
  let W := (A^2+B^2)*c+A*B*P
  have h₂ : B^2*v*Q = c*W*r^2+F*(B*v*s+c*(B-A)*r-B*(P+2*c)*r) := by
    unfold W
    rw [hQ,hF]
    linear_combination c*B^2*r^2*h
  have h₃ := dvd_add (dvd_mul_of_dvd_right h₁ (-c*W*r))
    (dvd_mul_of_dvd_left hg (Q*δ*(B*v*s+c*(B-A)*r-B*(P+2*c)*r)))
  have h₄ : g∣B^2*v*Q^2*δ := by
    convert h₃ using 1
    linear_combination Q*δ*h₂
  exact h₄

private theorem terminal (h : u*v=P+2*c)
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hu : 0<u) (hv : 0<v)
    (hr : 0≤r) (hs : 0<s) (ht : 2*c*r ≤ v*s)
    (hQ : Q=c*u*r^2-(P+2*c)*r*s+v*s^2)
    (hz : α=A ∧ β=B ∨ α=B ∧ β=A)
    (he : A*E*Q=s*(α*v*s+c*(β-α)*r))
    (hl : c*L*Q=c*r*(β*u*r+(α-β)*s))
    (hV : d*V+c*L+A*E=c*L*E+B) :
    ∃ F J G N : ℤ,
      0 < F ∧ (P^2-4*c^2)*F^2+N=G^2 ∧ A*d*Q^2*V=F*J ∧
      A*E*Q ≤ (P+2*c)*B*F^2 ∧
      (N=4*c*u*Q ∨ N=4*c*((A^2+B^2)*c+A*B*P)*v*Q) ∧
      (F=s ∨ F=B*v*s-c*(B-A)*r) ∧
      ∀ g : ℤ, g∣F → g∣J → g∣B^2*v*Q^2*(A*P+3*c*A-c*B) := by
  have h₀ : v ≤ P+2*c := h ▸ le_mul_of_one_le_left hv.le (by omega : 1≤u)
  have h₁ : 1 ≤ P+2*c := by omega
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨J,hJ,hg⟩ := product₁ hQ he hl hV
    refine ⟨s,J,_,_,hs,pell₁ h hQ,hJ,?_,.inl rfl,.inl rfl,hg⟩
    rw [he]
    have ht' : c*r ≤ v*s := by linarith only [ht,mul_nonneg (by omega : 0≤c) hr]
    have hdiff := mul_le_mul_of_nonneg_left ht' (show 0≤β-α by omega)
    have hv' := mul_le_mul_of_nonneg_right h₀ (show 0≤β*s by exact mul_nonneg (by omega) hs.le)
    have h₃ : α*v*s+c*(β-α)*r ≤ (P+2*c)*β*s := by linarith only [hdiff,hv']
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hs.le]
  let F := α*v*s-c*(α-β)*r
  have he' : β*E*Q=s*F := by rw [he]; unfold F; ring
  have hf : s ≤ F := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show 0 ≤ v*s-c*r by nlinarith only [ht,mul_nonneg (by omega : 0≤c) hr])
      (show 0 ≤ α-β by omega)
    have h₂ := le_mul_of_one_le_left hs.le (show 1≤β*v by
        have := mul_pos ha hv
        omega)
    unfold F
    linarith only [h₁,h₂]
  have hf' := hs.trans_le hf
  obtain ⟨J,hJ,hg⟩ := product₂ h hQ (show F=α*v*s-c*(α-β)*r by rfl) he' hl hV
  refine ⟨F,J,_,_,hf',pell₂ h hQ rfl,hJ,?_,.inr rfl,.inr rfl,hg⟩
  rw [he']
  apply (show s*F ≤ F^2 by rw [sq]; exact mul_le_mul_of_nonneg_right hf hf'.le).trans
  exact le_mul_of_one_le_left (sq_nonneg F) (by
    have := mul_pos (show 0<P+2*c by omega) (show 0<α by omega)
    omega)

private def Split (P U N : ℤ) : Prop :=
  ∃ w T R : ℤ, 0<w ∧ U=w*T ∧ N=w*R ∧ (T*N)^10≤P^31

private theorem split {U N w R : ℤ} (hw : 0<w) (ht : w ∣ U) (hn : N=w*R)
    (h : (R*U)^10 ≤ P^31) : Split P U N := by
  obtain ⟨T,ht⟩ := ht
  refine ⟨w,T,R,hw,ht,hn,?_⟩
  rw [hn,show T*(w*R)=R*U by rw [ht]; ring]
  exact h

private theorem split_nat {U N P : ℕ} (hu : 0<(U:ℤ)) (hn : 0<(N:ℤ))
    (hs : Split P U N) : ∃ w : ℕ, 0<w ∧ w∣U ∧ w∣N ∧ (U/w*N)^10 ≤ P^31 := by
  obtain ⟨w,T,R,hw,ht,hr,h⟩ := hs
  have hT : 0<T := pos_of_mul_pos_right (by rw [← ht];exact hu) hw.le
  have hR : 0<R := pos_of_mul_pos_right (by rw [← hr];exact hn) hw.le
  obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le hw.le
  obtain ⟨T,rfl⟩ := Int.eq_ofNat_of_zero_le hT.le
  obtain ⟨R,rfl⟩ := Int.eq_ofNat_of_zero_le hR.le
  have hi : U = w*T := by exact_mod_cast ht
  have hw' : 0<w := by exact_mod_cast hw
  refine ⟨w,hw',⟨T,hi⟩,⟨R,by exact_mod_cast hr⟩,?_⟩
  rw [hi,Nat.mul_div_cancel_left _ hw']
  exact_mod_cast h

private theorem transfer {b P D J F G U N V W c B n : ℤ} {m : ℕ}
    (hs : Split P U N) (hu₂ : P^2 ≤ 2*U) (hD : 0<D) (hF : 0<F) (hU : 0<U) (hN : 0<N) (hV : 0<V)
    (hD' : D≤P^4) (hU' : U≤P^4) (hN' : N≤P^4) (hW : 0<W) (hW' : W≤P^4)
    (h₀ : N^10 ≤ P^21) (h₁ : U ≤ P^2) (h₂ : D^10 ≤ P)
    (hg : ∀ g : ℤ, g∣F → g∣J → g∣W)
    (hsmall : ∀ g : ℤ, 0≤g → g∣F → g∣J → g^10 ≤ b)
    (he : U*F^2+N=G^2) (hd : D*V=F*J)
    (he' : n ≤ c*(P+2*c)*B*F^2) (hp : P=m) :
    ∃ D' J' F' G' U' N' : ℕ,
      0<D' ∧ 0<J' ∧ 0<F' ∧ 0<G' ∧ 0<U' ∧ 0<N' ∧ D'≤m^4 ∧ U'≤m^4 ∧ N'≤m^4 ∧
      F'.gcd J' ≤ m^4 ∧ U'*F'^2+N'=G'^2 ∧ (D':ℤ)*V=F'*J' ∧
      n ≤ c*(m+2*c)*B*(F':ℤ)^2 ∧ N'^10 ≤ m^21 ∧ U' ≤ m^2 ∧ D'^10 ≤ m ∧
      ((F'.gcd J':ℕ):ℤ)^10 ≤ b ∧ ∃ w : ℕ, 0<w ∧ w∣U' ∧ w∣N' ∧ (U'/w*N')^10 ≤ m^31 ∧ m^2 ≤ 2*U' := by
  have hJ : 0<J := by
    have hh : 0<F*J := by rw [← hd]; positivity
    exact pos_of_mul_pos_right hh hF.le
  have hG : G ≠ 0 := by
    have h : 0<G^2 := by rw [←he]; positivity
    exact fun h₅ => by simp [h₅] at h
  obtain ⟨D,rfl⟩ := Int.eq_ofNat_of_zero_le hD.le
  obtain ⟨J,rfl⟩ := Int.eq_ofNat_of_zero_le hJ.le
  obtain ⟨F,rfl⟩ := Int.eq_ofNat_of_zero_le hF.le
  obtain ⟨U,rfl⟩ := Int.eq_ofNat_of_zero_le hU.le
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le hN.le
  subst P
  have h₄ := hg (F.gcd J) (by exact_mod_cast Nat.gcd_dvd_left F J)
    (by exact_mod_cast Nat.gcd_dvd_right F J)
  have h₅ := Int.le_of_dvd hW h₄
  have h₆ := hsmall (F.gcd J) (Int.natCast_nonneg _) (by exact_mod_cast Nat.gcd_dvd_left F J)
    (by exact_mod_cast Nat.gcd_dvd_right F J)
  have h₇ : (G.natAbs:ℤ)^2=G^2 := by rw [Int.natCast_natAbs,sq_abs]
  rw [← h₇] at he
  obtain ⟨w,hw,hw₁,hw₂,hw₃⟩ := split_nat hU hN hs
  refine ⟨D,J,F,G.natAbs,U,N,?_,?_,?_,Int.natAbs_pos.mpr hG,?_,?_,?_,?_,?_,?_,?_,hd,he',?_,?_,?_,?_,⟨w,hw,hw₁,hw₂,hw₃,by exact_mod_cast hu₂⟩⟩
  all_goals first | exact_mod_cast hD | exact_mod_cast hJ | exact_mod_cast hF |
    exact_mod_cast hU | exact_mod_cast hN | exact_mod_cast hD' | exact_mod_cast hU' |
    exact_mod_cast hN' | exact_mod_cast h₅.trans hW' | exact_mod_cast he |
    exact_mod_cast h₀ | exact_mod_cast h₁ | exact_mod_cast h₂ | exact_mod_cast h₆

private theorem main {b : ℤ} {m : ℕ} {z : ℕ → ℤ} {p : ℕ} (hp₀ : P=p)
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hα : α=A ∨ α=B) (hm : 3 ≤ m) (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=c*α)
    (hz : ∀ i : ℕ, z (i+2)=P*z (i+1)-c^2*z i+(A+B)*c^(i+2))
    (he : z m=A*E*c^m) (hl : z (m-1)=L*c^m)
    (hv : d*V+c*L+A*E=c*L*E+B) (hv' : 0<V) (hd : 0<d) (hd' : d≤2)
    (hsmall : b=P^21 ∨ (b=P ∧ ∃ H : ℤ, A=c*d ∧ B=A+d*(H+1) ∧ c=H*d ∧ 2≤H)) :
    ∃ D J F G U N : ℕ, 0<D ∧ 0<J ∧ 0<F ∧ 0<G ∧ 0<U ∧ 0<N ∧ D≤p^4 ∧ U≤p^4 ∧ N≤p^4 ∧
      F.gcd J ≤ p^4 ∧ U*F^2+N=G^2 ∧ (D:ℤ)*V=F*J ∧
      z m ≤ c*(p+2*c)*B*(F:ℤ)^2 ∧ N^10 ≤ p^21 ∧ U ≤ p^2 ∧ D^10 ≤ p ∧
      ((F.gcd J:ℕ):ℤ)^10 ≤ b ∧ ∃ w : ℕ, 0<w ∧ w∣U ∧ w∣N ∧ (U/w*N)^10 ≤ p^31 ∧ p^2 ≤ 2*U := by
  let i := m-1
  let β := A+B-α
  let u := coeff P c (i+1)
  let v := coeff P c i
  let s := f P c (i+1)
  let r := f P c i
  let Q := c^i
  let W := (A^2+B^2)*c+A*B*P
  have hQ : Q=c^(m-1) := rfl
  have hi : i+1=m := by unfold i; omega
  have ha' : α=A ∧ β=B ∨ α=B ∧ β=A := by clear hsmall; unfold β; omega
  have hz' (j : ℕ) : z (j+2)=P*z (j+1)-c^2*z j+(α+β)*c^(j+2) := by
    rw [show α+β=A+B by unfold β; ring,hz]
  have hP : 0<P := (show 0<(100*c)^(100*m) by positivity).trans hp
  have hu : 0 < u := by unfold u; rcases pair P c i with h|h <;> omega
  have hv₁ : 0 < v := by unfold v; rcases pair P c i with h|h <;> omega
  have huv : u*v=P+2*c := (mul_comm ..).trans (mul_pair P c i)
  have hw : W=(A^2+B^2)*c+A*B*P := rfl
  obtain ⟨hU,hU',hn₁,hn₁',hn₂,hn₂',hD,hD',_,_,hδ,_,hg',hP'⟩ :=
    A211384ABC.pell_sizes hc ha hab hb hd hd' hu hv₁ huv hm hp hQ hw
  obtain ⟨h₁₀,h₂₀,h₃₀,h₄₀,h₅₀⟩ :=
    A211384ABC.pell_sharp_sizes hc ha hab hb hd hd' hu hv₁ huv hm hp hQ hw
  have h₃ : z (i+1)=c*s*(α*v*s+c*(β-α)*r) ∧ z i=c*r*(β*u*r+(α-β)*s) :=
    orbit h₀ h₁ hz' i
  have h₄ : c^m=c*Q := by rw [← hi,pow_succ']
  have hc₀ : 0<c := by omega
  have he₁ : A*E*Q=s*(α*v*s+c*(β-α)*r) := by
    apply mul_left_cancel₀ hc₀.ne'
    rw [hi,he,h₄] at h₃
    linear_combination h₃.1
  have hl₁ : c*L*Q=c*r*(β*u*r+(α-β)*s) := by
    have h₅ := h₃.2
    rw [show z i=L*c^m from hl,h₄] at h₅
    linear_combination h₅
  obtain ⟨hr,hs,ht⟩ := positive hc hP' i
  obtain ⟨F,J,G,N,hF,he₂,hd₂,hz₂,hN,hform,hg⟩ :=
    terminal huv hc ha hab hu hv₁ hr hs ht (norm_id P c i) ha' he₁ hl₁ hv
  have hN' : 0<N ∧ N≤P^4 ∧ N^10 ≤ P^21 := by
    rcases hN with h|h
    · rw [h]; exact ⟨hn₁,hn₁',h₁₀⟩
    rw [h]; exact ⟨hn₂,hn₂',h₂₀⟩
  have hz₃ : z m ≤ c*(P+2*c)*B*F^2 := by
    rw [he,h₄]
    linarith only [mul_le_mul_of_nonneg_left hz₂ hc₀.le]
  have hB : 0<B := ha.trans hab
  have hQ₁ : 0<Q := by unfold Q; positivity
  have hg₀ : 0<B^2*v*Q^2*(A*P+3*c*A-c*B) := by positivity
  have hs₁ : Split P (P^2-4*c^2) N := by
    have h₁ : P^2-4*c^2=(u*v)*(P-2*c) := by rw [huv];ring
    obtain ⟨hu',hv'⟩ := A211384ABC.pell_split_sizes hc ha hab hb hd hd' hu hv₁ huv hm hp hQ hw
    rcases hN with h|h
    · exact split hu (by rw [h₁]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
        (by rw [h];ring) hu'
    exact split hv₁ (by rw [h₁]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
      (by rw [h];ring) hv'
  have hU₂ : P^2 ≤ 2*(P^2-4*c^2) := by nlinarith only [pow_le_pow_left₀ (by positivity) hP' 2,sq_nonneg c]
  refine transfer hs₁ hU₂ hD hF hU hN'.1 hv' hD' hU' hN'.2.1 hg₀ hg'
    hN'.2.2 h₃₀ h₄₀ hg (by
      intro g hgg hgF hgJ
      rcases hsmall with hh|⟨hh,H,hA,hB',hC,hH⟩
      · rw [hh]
        exact (pow_le_pow_left₀ hgg (Int.le_of_dvd hg₀ (hg g hgF hgJ)) _).trans h₅₀
      rw [hh]
      exact small_gcd (i:=i) hc hH hC hA hB' hb hd hd' (by rwa [hi]) rfl hform hgF
        (hg g hgF hgJ)) he₂ hd₂ hz₃ hp₀

theorem factors_split {z : ℕ → ℤ} {P c A B α m E L d V : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hα : α=A ∨ α=B) (hm : 3 ≤ m) (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(A:ℤ)*E*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hv : d*V+c*L+A*E=c*L*E+B) (hv' : 0<V) (hd : 0<d) (hd' : d≤2) :
    ∃ D J F G U N : ℕ, 0<D ∧ 0<J ∧ 0<F ∧ 0<G ∧ 0<U ∧ 0<N ∧ D≤P^4 ∧ U≤P^4 ∧ N≤P^4 ∧
      F.gcd J ≤ P^4 ∧ U*F^2+N=G^2 ∧ D*V=F*J ∧
      z m ≤ (c:ℤ)*(P+2*c)*B*(F:ℤ)^2 ∧ N^10 ≤ P^21 ∧ U ≤ P^2 ∧ D^10 ≤ P ∧
      (F.gcd J)^10 ≤ P^21 ∧ ∃ w : ℕ, 0<w ∧ w∣U ∧ w∣N ∧ (U/w*N)^10 ≤ P^31 ∧ P^2 ≤ 2*U := by
  obtain ⟨D,J,F,G,U,N,hD,hJ,hF,hG,hU,hN,hD',hU',hN',hg,h₀',h₁',h₂,h₃,h₄,h₅,h₆,hs⟩ :=
    main (A:=(A:ℤ)) (B:=(B:ℤ)) (V:=(V:ℤ)) (d:=(d:ℤ)) (p:=P) rfl
      (by exact_mod_cast hc) (by exact_mod_cast ha) (by exact_mod_cast hab)
      (by exact_mod_cast hb) (by omega) hm (by exact_mod_cast hp) h₀ h₁ hz he hl
      (by exact_mod_cast hv) (by exact_mod_cast hv') (by exact_mod_cast hd) (by exact_mod_cast hd') (.inl rfl)
  exact ⟨D,J,F,G,U,N,hD,hJ,hF,hG,hU,hN,hD',hU',hN',hg,h₀',by exact_mod_cast h₁',h₂,h₃,h₄,h₅,by exact_mod_cast h₆,hs⟩

theorem factors_small {z : ℕ → ℤ} {P c A B α m E L d V H : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hα : α=A ∨ α=B) (hm : 3 ≤ m) (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(A:ℤ)*E*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hv : d*V+c*L+A*E=c*L*E+B) (hv' : 0<V) (hd : 0<d) (hd' : d≤2)
    (hA : A=c*d) (hB : B=A+d*(H+1)) (hC : c=H*d) (hh : 2≤H) :
    ∃ D J F G U N : ℕ, 0<D ∧ 0<J ∧ 0<F ∧ 0<G ∧ 0<U ∧ 0<N ∧ D≤P^4 ∧ U≤P^4 ∧ N≤P^4 ∧
      F.gcd J ≤ P^4 ∧ U*F^2+N=G^2 ∧ D*V=F*J ∧
      z m ≤ (c:ℤ)*(P+2*c)*B*(F:ℤ)^2 ∧ N^10 ≤ P^21 ∧ U ≤ P^2 ∧ D^10 ≤ P ∧
      (F.gcd J)^10 ≤ P ∧ ∃ w : ℕ, 0<w ∧ w∣U ∧ w∣N ∧ (U/w*N)^10 ≤ P^31 ∧ P^2 ≤ 2*U := by
  obtain ⟨D,J,F,G,U,N,hD,hJ,hF,hG,hU,hN,hD',hU',hN',hg,h₀',h₁',h₂,h₃,h₄,h₅,h₆,hs⟩ :=
    main (A:=(A:ℤ)) (B:=(B:ℤ)) (V:=(V:ℤ)) (d:=(d:ℤ)) (p:=P) rfl
      (by exact_mod_cast hc) (by exact_mod_cast ha) (by exact_mod_cast hab)
      (by exact_mod_cast hb) (by omega) hm (by exact_mod_cast hp) h₀ h₁ hz he hl
      (by exact_mod_cast hv) (by exact_mod_cast hv') (by exact_mod_cast hd) (by exact_mod_cast hd')
      (.inr ⟨rfl,H,by exact_mod_cast hA,by exact_mod_cast hB,by exact_mod_cast hC,by exact_mod_cast hh⟩)
  exact ⟨D,J,F,G,U,N,hD,hJ,hF,hG,hU,hN,hD',hU',hN',hg,h₀',by exact_mod_cast h₁',h₂,h₃,h₄,h₅,by exact_mod_cast h₆,hs⟩

theorem factors {z : ℕ → ℤ} {P c A B α m E L d V : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hα : α=A ∨ α=B) (hm : 3 ≤ m) (hp : (100*c)^(100*m)<P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(A:ℤ)*E*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hv : d*V+c*L+A*E=c*L*E+B) (hv' : 0<V) (hd : 0<d) (hd' : d≤2) :
    ∃ D J F G U N : ℕ, 0<D ∧ 0<J ∧ 0<F ∧ 0<G ∧ 0<U ∧ 0<N ∧ D≤P^4 ∧ U≤P^4 ∧ N≤P^4 ∧
      F.gcd J ≤ P^4 ∧ U*F^2+N=G^2 ∧ D*V=F*J ∧
      z m ≤ (c:ℤ)*(P+2*c)*B*(F:ℤ)^2 ∧ N^10 ≤ P^21 ∧ U ≤ P^2 ∧ D^10 ≤ P ∧
      (F.gcd J)^10 ≤ P^21 := by
  obtain ⟨D,J,F,G,U,N,hD,hJ,hF,hG,hU,hN,hD',hU',hN',hg,h₀',h₁',h₂,h₃,h₄,h₅,h₆,_⟩ :=
    factors_split hc ha hab hb hα hm hp h₀ h₁ hz he hl hv hv' hd hd'
  exact ⟨D,J,F,G,U,N,hD,hJ,hF,hG,hU,hN,hD',hU',hN',hg,h₀',h₁',h₂,h₃,h₄,h₅,h₆⟩

end A211384BoxPell
