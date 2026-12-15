import A211384ProngSimul

/-!
# A common lower bound for all aligned moduli

In the short nonconstant case v(K−2) ≤ Y+2.  Each interval straddling
the drop therefore has M(t) ≥ K−2.  The crowd bound excludes prime
powers with sufficiently small largest proper divisor.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem align_bound {p j : ℕ} (hp : p.Prime) (hj₀ : 6≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    let b := p*j
    let e := b+j
    let v := mult 2 e
    let K := mult 2 j
    v*(K-2)≤a (p-1)+2 ∧
    ∃ n, b<n ∧ n≤e ∧ a j^2<scale p*M n ∧
      ∀ i t, b≤ i*(t-1) → i*(t-1)<n → n≤ i*t → i*t≤e →
      K-2≤M t ∧ ¬t.Prime ∧
      (∀ r k, Nat.Prime r → t=r^(k+1) → j<3*(r^k+2)) := by
  intro b e v K
  have hp₀ : 3≤p := by omega
  have h₀ : 2≤K := mult_lower (by omega) 2
  have h₁ : 0<scale p := (scale_eq hp hp₀ hu).1
  have h₂ : a (p-1)=K*a j := by rw [hj];exact mult_eq ..
  have h₃ : v*(K-2)≤a (p-1)+2 := by
    obtain ⟨_,_,_,hv,h'⟩ := bracket hp hp₀ hu hj hw hne hs hs'
    change v+1=K*scale p at hv
    change K*scale p=a j+scale p+2 at h'
    have h₄ := Nat.mul_le_mul_left K (show 1≤ scale p by omega)
    have h₅ : v+1=a j+scale p+2 := by omega
    have h₆ := congrArg (fun x => K*x) h₅
    rw [Nat.mul_sub]
    simp only [mul_add,mul_one,mul_comm K v] at h₆ h₄
    omega
  obtain ⟨n,hn,hn',hg,hall⟩ := simultaneous hp hj₀ hu hj hw hne hs hs'
  refine ⟨h₃,n,hn,hn',hg,?_⟩
  intro i t hl hl' hr' hr
  obtain ⟨ht,_,ht',_⟩ := hall i t hl hl' hr' hr
  have h₄ : p≤b := Nat.le_mul_of_pos_right p (by omega)
  have h₅ := Nat.pos_of_mul_pos_right ((hp.pos.trans_le h₄).trans_le hl)
  have h₆ := Nat.pos_of_mul_pos_left ((hp.pos.trans_le h₄).trans_le hl)
  have h₇ := Nat.le_mul_of_pos_right i (by omega : 0<t)
  have hi : i≤j := by
    unfold e at hr
    rw [Nat.mul_sub,mul_one] at hl
    omega
  have h₈ : p≤t-1 := by
    exact Nat.le_of_mul_le_mul_right (hl.trans
      (by rw [mul_comm (t-1)];exact Nat.mul_le_mul_right _ hi)) (by omega : 0<j)
  have h₉ : K-2≤M t := by
    have h₁₀ := increasing (show p-1<t-1 by omega)
    have hv : 2≤v := mult_lower (by unfold e;omega) 2
    have h₁₁ := Nat.mul_le_mul_left v (greedy t (by omega))
    change a (t-1)<v*(a t-a (t-1)) at ht'
    by_contra! h
    have hhh := Nat.mul_le_mul_left v (show M t+1≤K-2 by omega)
    rw [mul_add,mul_one] at hhh
    omega
  refine ⟨h₉,ht,?_⟩
  intro r k hr ht
  by_contra! h
  have hh := lower (d:=r^k+2) hp (by omega) hu hj hw hne hs hs' (by omega) (by omega) (.inr h)
  have hhh := increasing (show r^k<r^k+1 by omega)
  have hhh' := increasing (show r^k+1<r^k+2 by omega)
  rw [ht] at h₉
  have := power_modulus hr k
  unfold K at h₉
  omega

#print axioms align_bound
end A211384Prong
