import A211384BridgeGcdQuadratic

/-!
# Size alternatives for a term sharing a divisor with Y

For c=gcd(E,Y) and g=gcd(E/c,H+1), either E is within the large
range E ≫ min(H²,√(HX)) or the fresh upper estimate holds with loss √(cg).
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

namespace SharedHalf
variable {X Y H E K D e c g J t m : ℕ}

theorem factor (hx : X=Y+1) (hd : E∣Y*(X*H+1)) (he : 0<E)
    (hc : c=E.gcd Y) (he' : e=E/c) (hg : g=e.gcd (H+1)) :
    0<c ∧ 0<e ∧ 0<g ∧ E=c*e ∧ e ∣ X*H+1 ∧ g ∣ c := by
  have hc' : 0<c := by rw [hc];exact Nat.gcd_pos_of_pos_left _ he
  have h₀ : E=c*e := by rw [he',hc];exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have h₁ : Y=c*(Y/c) := by rw [hc];exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have h₂ : e.Coprime (Y/c) := by
    rw [he',hc]
    exact Nat.coprime_div_gcd_div_gcd (by omega)
  have h₃ : e ∣ X*H+1 := by
    apply h₂.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hc'
    rw [←h₀,←mul_assoc,←h₁]
    exact hd
  have h₄ : g ∣ e := by rw [hg];exact Nat.gcd_dvd_left ..
  have h₅ : g ∣ Y*H := by
    have h₅ : g ∣ H+1 := by rw [hg];exact Nat.gcd_dvd_right ..
    apply (Nat.dvd_add_left h₅).mp
    rw [show Y*H+(H+1)=X*H+1 by rw [hx];ring]
    exact h₄.trans h₃
  have h₆ : g.Coprime H := by
    apply Nat.Coprime.of_dvd_left (h₄.trans h₃)
    rw [Nat.coprime_mul_right_add_left];exact Nat.coprime_one_left _
  exact ⟨hc',Nat.pos_of_mul_pos_left (show 0<c*e by omega),
    by rw [hg];exact Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _),h₀,h₃,
    by
      rw [hc]
      exact Nat.dvd_gcd (by rw [h₀];exact dvd_mul_of_dvd_right h₄ _) (h₆.dvd_of_dvd_mul_right h₅)⟩

theorem bound (hh : 1<H) (hd : 0<D) (he : 1<E) (hk : 1<K) (hx : 0<X)
    (hc : 0<c) (hg : 0<g) (he' : E=c*e) (h : X+K=K*E+1) (ht : 0<t)
    (ht' : e*t+(H+1)=H*K) (hm' : (D*g)*(c*K+t)=(H+1)*m)
    (h₀ : H-1 ≤ (16*(D*g)*max c t)^2 ∨ D*g*t<2*m) (hl : 100000*L 2≤L H)
    (hd' : D^100≤H) (hᵤ : 999*L H < 334*L X) :
    H^2 ≤ 16*E ∨ H*X ≤ 4*E^2 ∨ E^500 < X^293*(c*g)^250 := by
  have hh' : 0<H := by omega
  have hk' : 0<K := by omega
  have he₀ : 0<E := by omega
  have he₁ : 0<e := Nat.pos_of_mul_pos_left (show 0<c*e by omega)
  have h₁ : H*K ≤ 4*(e*t) := by
    have := Nat.mul_le_mul_left H (show 2≤K by omega)
    have := Nat.mul_pos he₁ ht
    omega
  have h₂ : D*g*t<2*m → H^2 ≤ 16*E := by
    intro h₀
    have h₃ : H*t ≤ 4*c*K := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<D*g by positivity)
      have h₄ := Nat.mul_le_mul_left (H+1) (show D*g*t≤2*m by omega)
      have h₅ := Nat.mul_le_mul_right (D*g*t) (show 2≤H by omega)
      linarith only [h₄,h₅,hm',Nat.zero_le m]
    apply Nat.le_of_mul_le_mul_right _ hk'
    linarith only [Nat.mul_le_mul_left H h₁,Nat.mul_le_mul_left (4*e) h₃,
      congrArg (·*K) he']
  rcases h₀ with h₀|h₀
  · by_cases h₃ : t≤c
    · right;left
      have h₄ : e*t≤E := by rw [he',mul_comm c];gcongr
      linarith only [Nat.mul_le_mul_left H (show X≤K*E by omega),Nat.mul_le_mul_right E h₁,
        Nat.mul_le_mul_right E h₄]
    right;right
    rw [max_eq_right (by omega : c≤t)] at h₀
    by_contra! he''
    have h₄ := lmono (Nat.mul_pos (pow_pos hx 293) (pow_pos (Nat.mul_pos hc hg) 250)) he''
    have h₅ := lmono (pow_pos hd 100) hd'
    have h₆ := lmono (Nat.mul_pos hk' he₀) (show K*E ≤ 2*X by
      have := Nat.mul_le_mul_left K (show 2≤E by omega)
      omega)
    have h₇ := lmono (Nat.mul_pos he₁ ht) (show e*t ≤ H*K by omega)
    have h₈ := lmono hh' (show H ≤ 2*(16*(D*g)*t)^2 by omega)
    have h₉ : L E=L c+L e := by rw [he',lmul hc he₁]
    rw [lmul (by positivity) (by positivity),lpow,lpow,lpow,lmul hc hg] at h₄
    rw [lpow] at h₅
    rw [lmul hk' he₀,lmul (by decide) hx] at h₆
    rw [lmul he₁ ht,lmul hh' hk'] at h₇
    rw [lmul (by decide) (by positivity),lpow,lmul (by positivity) ht,
      lmul (by decide) (by positivity),lmul hd hg,
      show L 16=4*L 2 by simpa using lpow 2 4] at h₈
    norm_num at h₄ h₅ h₈
    linarith only [h₄,h₅,h₆,h₇,h₈,h₉,hl,hᵤ,lpos hh]
  exact .inl (h₂ h₀)

end SharedHalf

theorem Early.shared_size {p H E K : ℕ} (hp : Early p H)
    (hl : 100000*L 2≤L H) (hk : 1<K) (he : 1<E)
    (hx : a p + K=K*E+1) (hv : E∣(a p-1)*(a p*H+1)) :
    let c := E.gcd (a p-1)
    let g := (E/c).gcd (H+1)
    g ∣ c ∧ (H^2 ≤ 16*E ∨ H*(a p) ≤ 4*E^2 ∨ E^500 < (a p)^293*(c*g)^250) := by
  intro c g
  obtain ⟨D,J,B,C,F,h⟩ := hp.twist
  have hx' := h.pos.1
  obtain ⟨hc,he₀,hg,he',hv',hgc⟩ := SharedHalf.factor
    (show a p=a p-1+1 by omega) hv (by omega) rfl rfl rfl
  have hx'' : a p+K=K*(c*(E/c))+1 := by rw [hx,←show E=c*(E/c) from he']
  obtain ⟨t,m,ht,hm,ht',hm'⟩ := SharedHalf.quotients h.hh hk h.hd hx'' hv' ⟨_,h.hv⟩ rfl
  have hu : H-1 ∣ D*a p := by
    have h' : (H-1) ∣ D*((a p-1)*H+1) := ⟨_,h.hu⟩
    have h'' : D*((a p-1)*H+1)=D*a p+D*(a p-1)*(H-1) := by
      have h₁ : 1≤H := h.hh.le
      nth_rw 1 [←Nat.sub_add_cancel h₁]
      have h₂ : a p-1+1=a p := by omega
      linear_combination D*h₂
    rw [h''] at h'
    exact (Nat.dvd_add_left (dvd_mul_left ..)).mp h'
  have hu' : H-1 ∣ D*g*a p := by
    rw [mul_right_comm];exact dvd_mul_of_dvd_left hu _
  exact ⟨hgc,SharedHalf.bound h.hh h.hd he hk (by omega) hc hg he' hx ht ht' hm'
    (SharedHalf.quadratic h.hh (Nat.mul_pos h.hd hg) ht hc hx'' ht' hm' hu') hl h.ht hp.upper⟩

theorem shared_half_size :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q →
        let c := (a q).gcd (a (p-1))
        large_five p ∨ ∃ H, Early p H ∧
          let g := (a q/c).gcd (H+1)
          g ∣ c ∧ (H^2 ≤ 16*a q ∨ H*a p ≤ 4*(a q)^2 ∨ (a q)^500 < (a p)^293*(c*g)^250) := by
  filter_upwards [early_avoid,eventually_ge_atTop 7] with p hw hp₀ hp hu q hq hpq c
  rcases hw hp hu with h | ⟨H,h,hb,_,hl⟩
  · exact .inl h
  have hq₀ : 3≤q := by omega
  have he := OMA.A211384.prime_increment q hq₀ hq
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy : a (q-1) < a (p-1) := increasing (by omega)
  obtain ⟨K,hK⟩ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hK
  have hK' : 1<K := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a (q-1)) hn
    rw [one_mul] at this
    omega
  have hv := term_dvd (show q ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [hb] at hv
  have h₀ := h.shared_size (E:=a q) hl hK' ((show 1<q by omega).trans_le (increasing.id_le q))
    (by rw [hx,hK,he];ring) (by rw [hx,Nat.add_sub_cancel,←hx];exact hv)
  rw [show a p-1=a (p-1) by omega] at h₀
  exact .inr ⟨H,h,h₀⟩

#print axioms shared_half_size

end A211384Bridge
