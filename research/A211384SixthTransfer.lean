import A211384SixthNormalize

/-!
# Prime escape for the residual identity

Under the explicit subspace assumption, no fixed finite set of primes
can contain all the primes where (H+1)U and (H−1)V differ in multiplicity
modulo six. For such an odd prime, either R or D also has multiplicity
not divisible by six.
-/

namespace A211384Sixth
open Filter Finset
set_option maxHeartbeats 2500000

private theorem compare {q A B H U V D c f : ℕ}
    (hh : 1<H) (ha : 0<A) (hb : 0<B)
    (hu : 0<U) (hv : 0<V) (hd : 0<D) (hc : 0<c) (hf : 0<f)
    (hu' : D*U=(H-1)*A*c^6) (hv' : D*V=(H+1)*B*f^6)
    (hne : A.factorization q % 6 ≠ B.factorization q % 6) :
    ((H+1)*U).factorization q % 6 ≠ ((H-1)*V).factorization q % 6 := by
  have h₁ := congrArg (fun n => Nat.factorization n q) hu'
  have h₂ := congrArg (fun n => Nat.factorization n q) hv'
  have hm : 0<H-1 := by omega
  have hp : 0<H+1 := by omega
  simp only [Nat.factorization_mul hd.ne' hu.ne',
    Nat.factorization_mul hd.ne' hv.ne',
    Nat.factorization_mul (Nat.mul_pos hm ha).ne' (pow_pos hc 6).ne',
    Nat.factorization_mul (Nat.mul_pos hp hb).ne' (pow_pos hf 6).ne',
    Nat.factorization_mul hm.ne' ha.ne',Nat.factorization_mul hp.ne' hb.ne',
    Nat.factorization_mul hm.ne' hv.ne',Nat.factorization_mul hp.ne' hu.ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h₁ h₂ ⊢
  omega

private theorem residue {q H U V G P R D : ℕ}
    (hh : 1<H) (hu : 0<U) (hv : 0<V) (hD : 0<D)
    (hG : 0<G) (hP : 0<P) (hR : 0<R)
    (hc : Nat.Coprime U V)
    (hmatch : q ∣ G → (q ∣ U → q ∣ H-1) ∧ (q ∣ V → q ∣ H+1)) (hq : q.Prime) (hq' : q≠2)
    (ht : U*V=G*P^6*R) (hd : H^2-1=G*D)
    (hne : ((H+1)*U).factorization q % 6 ≠ ((H-1)*V).factorization q % 6) :
    ¬6 ∣ R.factorization q ∨ ¬6 ∣ D.factorization q := by
  have h₀ : (H-1)*(H+1)=G*D := by
    rw [←hd,Nat.sub_mul,one_mul,mul_add,mul_one,←sq]
    omega
  have h₁ := congrArg (fun n => Nat.factorization n q) ht
  have h₂ := congrArg (fun n => Nat.factorization n q) h₀
  have hm : 0<H-1 := by omega
  have hp : 0<H+1 := by omega
  simp only [Nat.factorization_mul hu.ne' hv.ne',
    Nat.factorization_mul hm.ne' hp.ne',
    Nat.factorization_mul (Nat.mul_pos hG (pow_pos hP 6)).ne' hR.ne',
    Nat.factorization_mul hG.ne' (pow_pos hP 6).ne',
    Nat.factorization_mul hG.ne' hD.ne',
    Nat.factorization_mul hm.ne' hv.ne',Nat.factorization_mul hp.ne' hu.ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h₁ h₂ hne
  have h₃ : U.factorization q=0 ∨ V.factorization q=0 := by
    by_cases hq₀ : q ∣ U
    · have ht : ¬q ∣ V := fun h => hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hq₀ h)
      exact Or.inr (Nat.factorization_eq_zero_of_not_dvd ht)
    exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hq₀)
  have h₄ : (H-1).factorization q=0 ∨ (H+1).factorization q=0 := by
    by_cases hq₀ : q ∣ H-1
    · have ht : ¬q ∣ H+1 := by
        intro h
        have hq₂ := Nat.dvd_sub h hq₀
        rw [show H+1-(H-1)=2 by omega] at hq₂
        exact hq' ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq₂)
      exact Or.inr (Nat.factorization_eq_zero_of_not_dvd ht)
    exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hq₀)
  by_cases g : q ∣ G
  · obtain ⟨h₅,h₆⟩ := hmatch g
    have h₇ := hq.factorization_pos_of_dvd hG.ne' g
    by_cases h : q ∣ U
    · have h₈ := hq.factorization_pos_of_dvd hu.ne' h
      have h₉ := hq.factorization_pos_of_dvd hm.ne' (h₅ h)
      omega
    have h₈ := Nat.factorization_eq_zero_of_not_dvd h
    have h₉ := hq.factorization_pos_of_dvd hp.ne'
      (h₆ ((hq.dvd_mul.mp (g.trans (show G ∣ U*V by rw [ht,mul_assoc];exact dvd_mul_right ..))).resolve_left h))
    omega
  have h₅ := Nat.factorization_eq_zero_of_not_dvd g
  omega


private theorem matching {q X Y H G : ℕ} (hx : X=Y+1)
    (hg : G ∣ X*Y) (hq : q.Prime) (hq' : q ∣ G) :
    (q ∣ Y*H+1 → q ∣ H-1) ∧ (q ∣ X*H+1 → q ∣ H+1) := by
  have hq₀ := hq.dvd_mul.mp (hq'.trans hg)
  constructor
  · intro hu
    have hx' := hq₀.resolve_right (fun h =>
      hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).mp hu))
    have h := Nat.dvd_sub (dvd_mul_of_dvd_left hx' H) hu
    rw [hx,add_mul,one_mul,Nat.add_sub_add_left] at h
    exact h
  intro hv
  have hy' := hq₀.resolve_left (fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).mp hv))
  rw [hx,add_mul,one_mul,add_assoc] at hv
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hy' _)).mp hv

private theorem coph {H G D : ℕ} (hh : 1<H) (hd : H^2-1=G*D) : D.Coprime H := by
  apply Nat.coprime_of_dvd
  intro r hr hd' hh'
  have h₁ := Nat.dvd_sub (dvd_pow hh' (by decide : 2≠0)) (dvd_mul_of_dvd_right hd' G)
  have ht := one_lt_pow₀ hh (by decide : 2≠0)
  rw [← hd,show H^2-(H^2-1)=1 by omega] at h₁
  exact hr.not_dvd_one h₁

theorem transfer (hS : SubspaceEight) (s : Finset ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B X Y D L c f G P R,
      0<A → 0<B → X=Y+1 → G ∣ X*Y →
      (Y*H+1)*(X*H+1)=G*P^6*R → H^2-1=G*D →
      (∀ t : ℕ, A*B≠t^2) → (∀ t : ℕ, A^2*B≠t^3) →
      Critical A B H X D L c f →
      D*(Y*H+1)=(H-1)*A*c^6 → D*(X*H+1)=(H+1)*B*f^6 →
      ∃ q : ℕ, q.Prime ∧ q ∉ s ∧
        ((H+1)*(Y*H+1)).factorization q % 6 ≠ ((H-1)*(X*H+1)).factorization q % 6 ∧
        (¬6 ∣ R.factorization q ∨ ¬6 ∣ D.factorization q) := by
  filter_upwards [ratio_escape hS (insert 2 s),eventually_gt_atTop 1] with H h hh
  intro A B X Y D L c f G P R ha hb hx hg huv hd hs ht p hu hv
  obtain ⟨q,hq,hq',he⟩ := h A B X Y D L c f ha hb hx hs ht p (coph hh hd) hu hv
  have hq₂ : q≠2 := fun he => hq' (mem_insert.mpr (Or.inl he))
  have hq₀ : q ∉ s := fun he => hq' (mem_insert_of_mem he)
  have h₁ := compare hh ha hb (by positivity) (by positivity) p.hd p.hc p.hf hu hv he
  have h₂ : 0<G*P^6*R := by rw [←huv];positivity
  have hr := Nat.pos_of_mul_pos_left h₂
  have h₃ := Nat.pos_of_mul_pos_right h₂
  have hG := Nat.pos_of_mul_pos_right h₃
  have hP : 0<P := by
    by_contra! hn
    rw [show P=0 by omega] at h₃
    simp at h₃
  have hc : Nat.Coprime (Y*H+1) (X*H+1) := by
    rw [hx,add_mul,one_mul,add_right_comm,Nat.coprime_self_add_right,
      Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  exact ⟨q,hq,hq₀,h₁,residue hh (by positivity) (by positivity) p.hd hG hP hr
    hc (matching hx hg hq) hq hq₂ huv hd h₁⟩


private theorem critical_input {A B H X Y D c f : ℕ} (hx : X=Y+1)
    (hh : 3456 ≤ H) (hl : X^32 < H^100) (hr : H^100 < X^35)
    (hc : 0<c) (hf : 0<f) (hd : 0<D) (hd' : D^100≤H)
    (hu : D*(Y*H+1)=(H-1)*A*c^6) (hv : D*(X*H+1)=(H+1)*B*f^6) :
    ∃ L, Critical A B H X D L c f := by
  have h₀ := (sizes hh hl hr).1
  have h₁ : 1<H := by omega
  have h₂ : H≤Y+1 := by nlinarith only [h₀,hx,h₁]
  subst X
  rw [mul_assoc (H-1)] at hu
  rw [mul_assoc (H+1)] at hv
  obtain ⟨L,_,_,_,he,hw,_⟩ := square_error h₁ h₂ hd hu hv
  have h₃ : D*(Y+1) ≤ A*c^6 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H-1 by omega)
    rw [←hu]
    have ht := Nat.mul_le_mul_left D
      (show (H-1)*(Y+1) ≤ Y*H+1 by
        have hs := congrArg (·*(Y+1)) (Nat.sub_add_cancel (show 1 ≤ H by omega))
        nlinarith only [hs,h₂])
    nlinarith only [ht]
  have h₄ : D≤L := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H^2 by positivity)
    nlinarith only [h₃,hw,Nat.mul_le_mul_left D h₀,
      Nat.zero_le (B*f^6),Nat.zero_le (H*D),Nat.zero_le (H^2*D)]
  have h₅ : B*f^6 ≤ A*c^6 := by
    nlinarith only [he,Nat.mul_le_mul h₁ h₄]
  have h₆ : A*c^6 ≤ 2*D*(Y+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<H-1 by omega)
    rw [←hu]
    have hu₁ := Nat.mul_le_mul_right (D*(Y+1)) (show H ≤ 2*(H-1) by omega)
    have hu₂ := Nat.mul_le_mul_left D (show Y*H+1 ≤ (Y+1)*H by nlinarith only [h₁])
    nlinarith only [hu₁,hu₂]
  exact ⟨L,hc,hf,hd,h₄,he,hw,h₅,hd',hl.le,h₆⟩

theorem residual_escape (hS : SubspaceEight) (s : Finset ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ X Y G P R D : ℕ,
      X=Y+1 → X^32 < H^100 → H^100 < X^35 → G ∣ X*Y →
      (Y*H+1)*(X*H+1)=G*P^6*R → H^2-1=G*D → (R*D)^100 < H →
      ∃ q : ℕ, q.Prime ∧ q ∉ s ∧
        ((H+1)*(Y*H+1)).factorization q % 6 ≠ ((H-1)*(X*H+1)).factorization q % 6 ∧
        (¬6 ∣ R.factorization q ∨ ¬6 ∣ D.factorization q) := by
  filter_upwards [transfer hS s,eventually_ge_atTop 3456] with H h hh
  intro X Y G P R D hx hl hr hg h₁ h₂ hm
  obtain ⟨A,B,c,f,ha,hb,hc,hf,hab,_,hu,hv⟩ := split hx (by omega) hg h₁ h₂
  have h₃ : 0<R*D := hab ▸ Nat.mul_pos ha hb
  have hr₀ := Nat.pos_of_mul_pos_right h₃
  have hd₀ := Nat.pos_of_mul_pos_left h₃
  have hd₁ : D≤A*B := hab.symm ▸ Nat.le_mul_of_pos_left D hr₀
  have hd₂ := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D hr₀) 100).trans hm.le
  have h₄ : (A*B)^10 < H := by
    rw [hab]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right h₃ (by decide)) hm
  obtain ⟨hs,ht⟩ := obstruction hx hh hl hr ha hb hd₀ hd₁ h₄ hu hv
  obtain ⟨L,hp⟩ := critical_input hx hh hl hr hc hf hd₀ hd₂ hu hv
  exact h A B X Y D L c f G P R ha hb hx hg h₁ h₂ hs ht hp hu hv

end A211384Sixth
