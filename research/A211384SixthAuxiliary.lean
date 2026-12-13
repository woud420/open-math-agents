import A211384SixthError

/-!
# Additional square and cube obstructions from the integer L

Each of 2E and 2W is close to H²L. A square approximation gives a
positive gap whose square is a multiple of L. A cube approximation
gives a gap d with H² dividing (d³+8A²D)³ or (d³+8B²D)³.
The size estimates in the sixth-power window exclude both.
-/

namespace A211384Sixth
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 5000

private theorem lift {x y n : ℕ} (hn : n≠0) (h : x^n < y^n) : x < y :=
  (Nat.pow_left_strictMono hn).lt_iff_lt.mp h

private theorem bounds {H X Y E W D K L : ℕ}
    (hx : X=Y+1) (hh : 2^80 ≤ H) (hl : X^32 < H^100) (hr : H^100 < X^35)
    (hd : 0<D) (hk : D≤K) (hs : K^10 < H)
    (hu : D*(Y*H+1)=(H-1)*E) (hv : D*(X*H+1)=(H+1)*W)
    (hL : E+W+H*D=H^2*L) :
    1000*D^2 < L ∧ H^2*L ≤ 4*D*X ∧ 16*L < H^2 := by
  have ht : 2 ≤ H := by omega
  have h₁ : 0<K := hd.trans_le hk
  have h₂ := Nat.pow_le_pow_left hk 10
  have h₃ : D^10 < H := h₂.trans_lt hs
  have h₄ : D≤H := (Nat.le_self_pow (by decide) _).trans h₃.le
  have h₅ : H ≤ X := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 35 ≤ 100)
    exact hr.not_ge ((Nat.pow_le_pow_left h.le 35).trans hp)
  have h₆ : D*X ≤ 2*W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H by omega)
    have h₇ := Nat.le_mul_of_pos_left W (show 0 < H by omega)
    nlinarith only [hv,h₇,Nat.zero_le D]
  have h₇ : 1000*D^2 < L := by
    have h₈ : 2000*D*H^2 < X := by
      apply lift (by decide : 70 ≠ 0)
      apply lt_of_le_of_lt _ ((Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0)).trans_le
        (by rw [←pow_mul]))
      rw [mul_pow,mul_pow,←pow_mul,show D^70=(D^10)^7 by ring]
      have hv₁ : (2000:ℕ)^70 ≤ H^53 := by
        exact (show (2000:ℕ)^70 ≤ (2^80)^53 by decide).trans (Nat.pow_le_pow_left hh 53)
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hv₁ (Nat.pow_le_pow_left h₃.le 7))).trans
        (by rw [←pow_add,←pow_add,←pow_mul])
    apply Nat.lt_of_mul_lt_mul_left (a:=2*H^2)
    nlinarith only [Nat.mul_lt_mul_of_pos_left h₈ hd,h₆,hL,Nat.zero_le E,Nat.zero_le (H*D)]
  have h₈ : H^2*L ≤ 4*D*X := by
    have h₉ : E ≤ 2*D*X := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < H-1 by omega)
      rw [←hu]
      have hu₁ := Nat.mul_le_mul_right (D*X) (show H ≤ 2*(H-1) by omega)
      have hu₂ := Nat.mul_le_mul_left D (show Y*H+1 ≤ X*H by rw [hx];nlinarith only [ht])
      nlinarith only [hu₁,hu₂]
    have h₁₀ : W ≤ D*X := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < H+1 by omega)
      rw [←hv]
      nlinarith only [Nat.le_mul_of_pos_right D (show 0 < X by omega)]
    nlinarith only [h₉,h₁₀,hL,Nat.mul_le_mul_right D h₅]
  refine ⟨h₇,h₈,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=H^2)
  have h₉ : 64*D*X < H^4 := by
    apply lift (by decide : 32 ≠ 0)
    rw [mul_pow,mul_pow,←pow_mul]
    have h₁₀ : (64:ℕ)^32 ≤ H^24 :=
      (show (64:ℕ)^32 ≤ (2^80)^24 by decide).trans (Nat.pow_le_pow_left hh 24)
    have h₁₁ : D^32 ≤ H^4 := by
      refine (Nat.pow_le_pow_right hd (by decide : 32≤40)).trans ?_
      rw [show D^40=(D^10)^4 by ring]
      exact Nat.pow_le_pow_left h₃.le _
    exact (Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul h₁₀ h₁₁) hl (by positivity)).trans_le
      (by rw [←pow_add,←pow_add])
  nlinarith only [h₈,h₉]


private theorem sq_gap {H L D T U : ℕ}
    (hd : 0<D) (hl : 1000*D^2 < L) (hb : 16*L < H^2)
    (ht : H*L ≤ T) (ht' : L ∣ T+D) (hu : L ∣ U^2)
    (he : U^2 < T^2) (he' : T^2 ≤ U^2+2*L^2) :
    False := by
  have h₀ : 0<L := by omega
  obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le (lift (by decide : 2 ≠ 0) he).le
  have h₁ : L ∣ (D+d)^2 := by
    have h₁ : L ∣ (U+(D+d)) := by
      rw [show U+(D+d)=T+D by omega]
      exact ht'
    have h₂ := dvd_mul_of_dvd_left h₁ (D+d)
    have h₃ := dvd_mul_of_dvd_left h₁ U
    rw [add_mul,mul_comm (D+d),←sq] at h₃
    rw [add_mul,←sq] at h₂
    exact (Nat.dvd_add_right ((Nat.dvd_add_right hu).mp h₃)).mp h₂
  have h₂ := Nat.le_of_dvd (show 0 < (D+d)^2 by positivity) h₁
  have h₃ : H*d ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_left _ h₀
    have h₄ := Nat.mul_le_mul_right d ht
    rw [hd'] at h₄ he'
    nlinarith only [h₄,he',Nat.zero_le (U*d)]
  have h₄ : d^2*H^2 ≤ 4*L^2 := by
    have := Nat.pow_le_pow_left h₃ 2
    nlinarith only [this]
  have h₅ : 4*d^2 < L := by
    apply Nat.lt_of_mul_lt_mul_left (a:=H^2)
    nlinarith only [h₄,Nat.mul_lt_mul_of_pos_left hb h₀]
  have h₆ : (D+d)^2 ≤ 2*D^2+2*d^2 := by
    rcases le_total D d with hi|hi
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi
      rw [hr]
      nlinarith only [sq_nonneg r]
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi
    rw [hr]
    nlinarith only [sq_nonneg r]
  omega

private theorem squares {H E W D L : ℕ} (hh : 2 ≤ H)
    (hd : 0<D) (hl : 1000*D^2 < L) (hb : 16*L < H^2)
    (he : H*E + H*D = H*W + E + W)
    (hL : E+W+H*D=H^2*L) :
    (∀ U : ℕ, 8*L*E ≠ U^2) ∧ (∀ U : ℕ, 8*L*W ≠ U^2) := by
  have h₀ : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have h₁ : L ≤ H*L := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : 2*L ≤ H*L := Nat.mul_le_mul_right L hh
  have h₃ : E+2*D=W+H*L := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<H)
    nlinarith only [he,hL]
  have h₄ : 1000*D ≤ L := by omega
  have h₅ := Nat.mul_le_mul_left L h₄
  have h₆ := Nat.one_le_pow 2 L (by omega)
  have h₇ := congrArg (L*·) h₃
  have h₈ := congrArg (L*·) hL
  constructor
  · intro U hu
    let T := 2*H*L+L-D
    have ht : T+D=2*H*L+L := by unfold T; exact Nat.sub_add_cancel (by omega)
    have h₉ : T^2=U^2+L^2+6*D*L+D^2 := by
      have h₁₀ := congrArg (·^2) ht
      have h₁₁ := congrArg (D*·) ht
      nlinarith only [h₇,h₈,h₁₀,h₁₁,hu]
    apply sq_gap hd hl hb (show H*L≤T by nlinarith only [ht,h₁,h₄,hd])
    · rw [ht]
      exact dvd_add (dvd_mul_left ..) (dvd_refl L)
    · rw [←hu]
      exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · omega
    nlinarith only [h₉,h₅,h₆,hl,Nat.le_self_pow (by decide : 2≠0) L]
  intro U hu
  let T := 2*H*L-L-D
  have ht : T+D+L=2*H*L := by
    unfold T
    rw [mul_assoc]
    omega
  have h₉ : T^2+6*D*L=U^2+L^2+D^2 := by
    have h₁₀ := congrArg (·^2) ht
    have h₁₁ := congrArg ((D+L)*·) ht
    nlinarith only [h₇,h₈,h₁₀,h₁₁,hu]
  apply sq_gap hd hl hb (show H*L≤T by nlinarith only [ht,h₂,h₄,hd])
  · apply (Nat.dvd_add_left (dvd_refl L)).mp
    rw [ht]
    exact dvd_mul_left ..
  · rw [←hu]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  · nlinarith only [h₉,h₅,h₆,sq_nonneg D]
  nlinarith only [h₉,h₅,h₆,hl,Nat.le_self_pow (by decide : 2≠0) L,Nat.zero_le (D*L)]


private theorem absorb {s q d k H : ℕ}
    (hq : H^2 ∣ q^3)
    (hu : (H ∣ s^3+k ∧ s=q+d) ∨ (s^3 ≡ k [MOD H] ∧ q=s+d)) :
    H^2 ∣ (d^3+k)^3 := by
  let g := H.gcd q
  have hg : H^2 ∣ g^3 := by
    unfold g
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (pow_dvd_pow _ (by decide)) hq
  apply hg.trans
  apply pow_dvd_pow_of_dvd
  have h₀ : g ∣ H := Nat.gcd_dvd_left ..
  have h₁ : g ∣ q := Nat.gcd_dvd_right ..
  rcases hu with ⟨hu,he⟩|⟨hu,he⟩
  · have h₂ : d^3+k + q*(3*d^2+3*q*d+q^2) = s^3+k := by rw [he];ring
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left h₁ _)).mp (by rw [h₂];exact h₀.trans hu)
  have h₂ : d^3+s^3+3*q*s*d = q^3 := by rw [he]; ring
  have h₃ := (dvd_pow_self H (by decide : 2 ≠ 0)).trans hq
  have h₄ : H ∣ d^3+k + 3*q*s*d := Nat.modEq_zero_iff_dvd.mp
    (((hu.symm.add_left (d^3)).add_right (3*q*s*d)).trans (by rw [h₂];exact h₃.modEq_zero_nat))
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h₁ 3) _) _)).mp (h₀.trans h₄)

private theorem gap_bound {s q d H : ℕ} (hq : 0<q)
    (h : (s=q+d ∧ H*s^3 ≤ H*q^3+2*q^3) ∨ (q=s+d ∧ H*q^3 ≤ H*s^3+2*q^3)) :
    H*d ≤ 2*q := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 2)
  rcases h with ⟨he,h⟩|⟨he,h⟩
  · have hl : d*q^2+q^3 ≤ s^3 := by
      rw [he]
      nlinarith only [Nat.zero_le (q^2*d),Nat.zero_le (q*d^2),Nat.zero_le (d^3)]
    nlinarith only [h,Nat.mul_le_mul_left H hl]
  have hl : d*q^2+s^3 ≤ q^3 := by
    rw [he]
    nlinarith only [Nat.zero_le (s^2*d),Nat.zero_le (s*d^2)]
  nlinarith only [h,Nat.mul_le_mul_left H hl]


private theorem small_gap {H K A q d L D X : ℕ} (hh : 2^80 ≤ H) (hl : X^32 < H^100)
    (ha : 0<A) (hd : 0<D) (hA : A≤K) (hk : D≤K) (hs : K^10 < H)
    (hL : H^2*L ≤ 4*D*X) (h₁ : H*d ≤ 2*q)
    (h₂ : q^3=4*A^2*H^2*L) (h₃ : H^2 ∣ (d^3+8*A^2*D)^3) :
    False := by
  have h₄ := Nat.pow_le_pow_left h₁ 3
  have h₅ := Nat.mul_le_mul_left (4*A^2) hL
  have h₆ : H^3*d^3 ≤ 128*K^3*X := by
    have hm := Nat.mul_le_mul_right X (Nat.mul_le_mul (Nat.pow_le_pow_left hA 2) hk)
    nlinarith only [hm,h₄,h₅,h₂]
  have h₈ : 8*A^2*D ≤ 8*K^3 := by
    nlinarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hA 2) hk]
  have h₉ : H^3*(d^3+8*A^2*D) ≤ 136*K^3*(X+H^3) := by
    nlinarith only [h₆,Nat.mul_le_mul_left (H^3) h₈,
      Nat.zero_le (K^3*X),Nat.zero_le (K^3*H^3)]
  have h₁₀ := Nat.le_of_dvd (show 0 < (d^3+8*A^2*D)^3 by positivity) h₃
  let W := max X (H^3)
  have h₁₁ : H^11 ≤ (272*K^3*W)^3 := by
    have hl' : H^3*(d^3+8*A^2*D) ≤ 272*K^3*W := by
      have hw := Nat.mul_le_mul_left (136*K^3)
        (show X+H^3 ≤ 2*W by unfold W; omega)
      nlinarith only [hw,h₉]
    have hm := Nat.pow_le_pow_left hl' 3
    rw [mul_pow (H^3),←pow_mul] at hm
    rw [show H^11=H^9*H^2 by ring]
    exact (Nat.mul_le_mul_left (H^9) h₁₀).trans hm
  have h₁₂ : W^32 ≤ H^100 := by
    unfold W
    rcases le_total X (H^3) with h|h
    · rw [max_eq_right h,←pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    rw [max_eq_left h]
    exact hl.le
  have h₁₃ := Nat.pow_le_pow_left h₁₁ 32
  rw [←pow_mul,←pow_mul,mul_pow,mul_pow,←pow_mul,
    show W^(3*32)=(W^32)^3 by ring] at h₁₃
  have h₁₄ : (272:ℕ)^(3*32) ≤ H^12 :=
    (show (272:ℕ)^(3*32) ≤ (2^80)^12 by decide).trans (Nat.pow_le_pow_left hh 12)
  have h₁₅ : K^(3*(3*32)) ≤ H^29 := by
    apply le_trans (Nat.pow_le_pow_right (show 0<K by omega) (by decide : 3*(3*32) ≤ 10*29))
    rw [pow_mul]
    exact Nat.pow_le_pow_left hs.le _
  have h₁₆ := Nat.mul_le_mul (Nat.mul_le_mul h₁₄ h₁₅) (Nat.pow_le_pow_left h₁₂ 3)
  rw [←pow_mul H 100,←pow_add,←pow_add] at h₁₆
  exact (Nat.pow_lt_pow_right (show 1<H by omega) (by decide : 12+29+100*3 < 11*32)).not_ge
    (h₁₃.trans h₁₆)


private theorem cubes {H E W L A D X K C : ℕ} (hh : 2^80 ≤ H) (hl : X^32 < H^100)
    (ha : 0<A) (hd : 0<D) (hA : A≤K) (hk : D≤K) (hs : K^10 < H)
    (hL : H^2*L ≤ 4*D*X) (h₀ : 1000*D^2 < L)
    (h₁ : (E=A*C^6 ∧ H ∣ E+D) ∨ (W=A*C^6 ∧ W ≡ D [MOD H]))
    (h₂ : E+2*D=W+H*L) (h₃ : E+W+H*D=H^2*L) :
    ∀ t : ℕ, 4*A^2*H^2*L ≠ t^3 := by
  intro q hq
  have hp : 0<H := by omega
  have hL₀ : 0<L := by omega
  have hq₀ : 0<q := by
    by_contra! h
    have hq₁ : 0<q^3 := by rw [←hq];positivity
    rw [show q=0 by omega] at hq₁
    simp at hq₁
  let s := 2*A*C^2
  have hq₁ : H^2 ∣ q^3 := by
    rw [←hq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hd₀ : 1000*D ≤ L := (Nat.mul_le_mul_left 1000
    (Nat.le_self_pow (by decide : 2≠0) _)).trans h₀.le
  have hd₁ := Nat.mul_le_mul_left H hd₀
  have hd₂ := Nat.le_mul_of_pos_left D hp
  have hd₃ := Nat.le_mul_of_pos_left L hp
  have hd₄ := Nat.mul_le_mul_left (H^2) hd₀
  have hd₅ := Nat.mul_le_mul_right D (Nat.le_self_pow (by decide : 2≠0) H)
  rcases h₁ with ⟨h₁,hu⟩|⟨h₁,hv⟩
  · have hC : s^3 = 8*A^2*E := by rw [h₁]; unfold s;ring
    have h₄ : q^3 ≤ s^3 := by
      rw [hC,← hq]
      have h₅ : H^2*L ≤ 2*E := by nlinarith only [h₂,h₃,hd₁,hd₂,hd₃,hd]
      nlinarith only [Nat.mul_le_mul_left (4*A^2) h₅]
    have h₅ : H*s^3 ≤ H*q^3+2*q^3 := by
      rw [hC,← hq]
      have h₆ : 2*H*E ≤ H*(H^2*L)+2*H^2*L := by
        nlinarith only [congrArg (H*·) h₂,congrArg (H*·) h₃,
          Nat.zero_le (H*D),Nat.zero_le (H^2*D),Nat.zero_le (H^2*L)]
      nlinarith only [Nat.mul_le_mul_left (4*A^2) h₆]
    obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le
      ((Nat.pow_left_strictMono (by decide : 3 ≠ 0)).le_iff_le.mp h₄)
    have hu' : H ∣ s^3+8*A^2*D := by
      rw [hC,←mul_add]
      exact dvd_mul_of_dvd_right hu _
    exact small_gap hh hl ha hd hA hk hs hL (gap_bound hq₀ (.inl ⟨he,h₅⟩)) hq.symm
      (absorb hq₁ (.inl ⟨hu',he⟩))
  have hC : s^3 = 8*A^2*W := by rw [h₁]; unfold s;ring
  have h₄ : s^3 ≤ q^3 := by
    rw [hC,← hq]
    have h₅ : 2*W ≤ H^2*L := by nlinarith only [h₂,h₃,hd₁,hd₂,hd₃,hd]
    nlinarith only [Nat.mul_le_mul_left (4*A^2) h₅]
  have h₅ : H*q^3 ≤ H*s^3+2*q^3 := by
    rw [hC,← hq]
    have h₆ : H*(H^2*L) ≤ 2*H*W+2*H^2*L := by
      nlinarith only [congrArg (H*·) h₂,congrArg (H*·) h₃,hd₄,hd₅,Nat.zero_le (H*D)]
    nlinarith only [Nat.mul_le_mul_left (4*A^2) h₆]
  obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le
    ((Nat.pow_left_strictMono (by decide : 3 ≠ 0)).le_iff_le.mp h₄)
  have hv' : s^3 ≡ 8*A^2*D [MOD H] := by
    rw [hC]
    exact hv.mul_left _
  exact small_gap hh hl ha hd hA hk hs hL (gap_bound hq₀ (.inr ⟨he,h₅⟩)) hq.symm
    (absorb hq₁ (.inr ⟨hv',he⟩))

theorem auxiliary {A B H X Y D C F L : ℕ} (hx : X=Y+1)
    (hh : 2^80 ≤ H) (hl : X^32 < H^100) (hr : H^100 < X^35)
    (ha : 0<A) (hb : 0<B) (hd : 0<D) (hd' : D≤A*B) (hs : (A*B)^10 < H)
    (hu : D*(Y*H+1)=(H-1)*A*C^6) (hv : D*(X*H+1)=(H+1)*B*F^6)
    (hL : A*C^6+B*F^6+H*D=H^2*L) :
    (∀ t : ℕ, 2*A*L ≠ t^2) ∧ (∀ t : ℕ, 2*B*L ≠ t^2) ∧
    (∀ t : ℕ, 4*A^2*H^2*L ≠ t^3) ∧ (∀ t : ℕ, 4*B^2*H^2*L ≠ t^3) := by
  rw [mul_assoc (H-1)] at hu
  rw [mul_assoc (H+1)] at hv
  obtain ⟨h₁,h₂,h₃⟩ := bounds hx hh hl hr hd hd' hs hu hv hL
  obtain ⟨h₄,h₅,h₆⟩ := congruences (W:=B*F^6) (by omega : 1<H) hu (by rwa [←hx])
  have h₇ : A*C^6+2*D=B*F^6+H*L := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<H)
    nlinarith only [h₆,hL]
  obtain ⟨h₈,h₉⟩ := squares (by omega) hd h₁ h₃ h₆ hL
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    apply h₈ (2*t*C^3)
    rw [mul_pow,mul_pow,←ht]
    ring
  · intro t ht
    apply h₉ (2*t*F^3)
    rw [mul_pow,mul_pow,←ht]
    ring
  · exact cubes hh hl ha hd (Nat.le_mul_of_pos_right _ hb) hd' hs h₂ h₁
      (C:=C) (.inl ⟨rfl,h₄⟩) h₇ hL
  exact cubes hh hl hb hd (Nat.le_mul_of_pos_left _ ha) hd' hs h₂ h₁
    (C:=F) (.inr ⟨rfl,h₅⟩) h₇ hL

end A211384Sixth
