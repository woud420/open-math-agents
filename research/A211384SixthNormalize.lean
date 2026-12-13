import A211384SixthCore

/-!
# Cancellation of a common scale

A common divisor of A and B divides D since U,V are coprime.
If D divides H²−1, the same divisor is coprime to H and divides L.
Dividing through therefore preserves integrality and criticality.
-/

namespace A211384Sixth
open Filter Finset
set_option maxHeartbeats 1800000

private theorem common_D {X Y H A B D c f t : ℕ} (hx : X=Y+1)
    (hu : D*(Y*H+1)=(H-1)*A*c^6) (hv : D*(X*H+1)=(H+1)*B*f^6)
    (hta : t ∣ A) (htb : t ∣ B) : t ∣ D := by
  have hd : t ∣ D*(Y*H+1) := by
    rw [hu]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hta _) _
  have hd' : t ∣ D*(X*H+1) := by
    rw [hv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right htb _) _
  rw [hx,add_mul,one_mul,add_right_comm,mul_add] at hd'
  have hdh := (Nat.dvd_add_right hd).mp hd'
  rw [mul_add,mul_one,mul_comm Y H,←mul_assoc] at hd
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdh _)).mp hd

private theorem common_L {H A B D c f t L : ℕ}
    (p : A*c^6+2*D=B*f^6+H*L)
    (hta : t ∣ A) (htb : t ∣ B) (htd : t ∣ D) (ht : t.Coprime H) :
    t ∣ L := by
  have h : t ∣ A*c^6+2*D := dvd_add (dvd_mul_of_dvd_left hta _)
    (dvd_mul_of_dvd_right htd _)
  rw [p] at h
  exact ht.dvd_of_dvd_mul_left ((Nat.dvd_add_right (dvd_mul_of_dvd_left htb _)).mp h)

private theorem divide {a b d l H X c f t : ℕ} (ht : 0<t)
    (p : Critical (t*a) (t*b) H X (t*d) (t*l) c f) :
    Critical a b H X d l c f := by
  have hd := Nat.pos_of_mul_pos_left p.hd
  have hl := Nat.le_of_mul_le_mul_left p.hl ht
  have he : a*c^6+2*d=b*f^6+H*l := by
    apply Nat.eq_of_mul_eq_mul_left ht
    nlinarith only [p.h₁]
  have hw : a*c^6+b*f^6+H*d=H^2*l := by
    apply Nat.eq_of_mul_eq_mul_left ht
    nlinarith only [p.h₂]
  have hge : b*f^6 ≤ a*c^6 := by
    apply Nat.le_of_mul_le_mul_left _ ht
    nlinarith only [p.h₃]
  have hD := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left d ht) 100).trans p.hD
  have he' : a*c^6 ≤ 2*d*X := by
    apply Nat.le_of_mul_le_mul_left _ ht
    nlinarith only [p.he]
  exact ⟨p.hc,p.hf,hd,hl,he,hw,hge,hD,p.hX,he'⟩

theorem normalized {A B H X Y D L c f : ℕ}
    (ha : 0<A) (hb : 0<B) (hx : X=Y+1)
    (hs : ∀ t : ℕ, A*B≠t^2) (ht : ∀ t : ℕ, A^2*B≠t^3)
    (p : Critical A B H X D L c f) (hc : D.Coprime H)
    (hu : D*(Y*H+1)=(H-1)*A*c^6) (hv : D*(X*H+1)=(H+1)*B*f^6) :
    ∃ a b d l : ℕ, 0<a ∧ 0<b ∧ A=(A.gcd B)*a ∧ B=(A.gcd B)*b ∧
      (∀ t : ℕ, a*b≠t^2) ∧ (∀ t : ℕ, a^2*b≠t^3) ∧
      Critical a b H X d l c f := by
  let t := A.gcd B
  have hta : t ∣ A := Nat.gcd_dvd_left ..
  have htb : t ∣ B := Nat.gcd_dvd_right ..
  have htd := common_D hx hu hv hta htb
  have htl := common_L p.h₁ hta htb htd (hc.of_dvd_left htd)
  obtain ⟨a,hA⟩ := hta
  obtain ⟨b,hB⟩ := htb
  obtain ⟨d,hD⟩ := htd
  obtain ⟨l,hL⟩ := htl
  have ht₀ : 0<t := Nat.gcd_pos_of_pos_left B ha
  have ha₀ := Nat.pos_of_mul_pos_left (show 0<t*a by omega)
  have hb₀ := Nat.pos_of_mul_pos_left (show 0<t*b by omega)
  refine ⟨a,b,d,l,ha₀,hb₀,hA,hB,?_,?_,?_⟩
  · intro z hz
    apply hs (t*z)
    rw [hA,hB,mul_pow,←hz]
    ring
  · intro z hz
    apply ht (t*z)
    rw [hA,hB,mul_pow t z,←hz]
    ring
  apply divide ht₀
  rw [←hA,←hB,←hD,←hL]
  exact p


private theorem discrepancy {A B a b q : ℕ}
    (ha : 0<a) (hb : 0<b) (hA : A=(A.gcd B)*a) (hB : B=(A.gcd B)*b)
    (hg : 0<A.gcd B) (hq : q.Prime)
    (h : ¬6 ∣ a.factorization q ∨ ¬6 ∣ b.factorization q) :
    A.factorization q % 6 ≠ B.factorization q % 6 := by
  have h₁ : a.Coprime b := by
    have h₂ := Nat.coprime_div_gcd_div_gcd hg
    have h₃ : A / A.gcd B = a := Nat.div_eq_of_eq_mul_right hg hA
    have h₄ : B / A.gcd B = b := Nat.div_eq_of_eq_mul_right hg hB
    rwa [h₃,h₄] at h₂
  have h₂ : A.factorization q = (A.gcd B).factorization q+a.factorization q := by
    conv_lhs => rw [hA]
    rw [Nat.factorization_mul hg.ne' ha.ne',Finsupp.add_apply]
  have h₃ : B.factorization q = (A.gcd B).factorization q+b.factorization q := by
    conv_lhs => rw [hB]
    rw [Nat.factorization_mul hg.ne' hb.ne',Finsupp.add_apply]
  by_cases hd : q ∣ a
  · have h₄ : ¬q ∣ b := fun hh => hq.not_dvd_one (h₁.gcd_eq_one ▸ Nat.dvd_gcd hd hh)
    have h₅ := Nat.factorization_eq_zero_of_not_dvd h₄
    omega
  have h₄ := Nat.factorization_eq_zero_of_not_dvd hd
  omega

theorem ratio_escape (hS : SubspaceEight) (s : Finset ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B X Y D L c f, 0<A → 0<B → X=Y+1 →
      (∀ t : ℕ, A*B≠t^2) → (∀ t : ℕ, A^2*B≠t^3) →
      Critical A B H X D L c f → D.Coprime H →
      D*(Y*H+1)=(H-1)*A*c^6 → D*(X*H+1)=(H+1)*B*f^6 →
      ∃ q : ℕ, q.Prime ∧ q ∉ s ∧ A.factorization q % 6 ≠ B.factorization q % 6 := by
  filter_upwards [prime_escape hS s] with H h
  intro A B X Y D L c f ha hb hx hs ht p hc hu hv
  obtain ⟨a,b,d,l,ha₀,hb₀,hA,hB,h₂,h₃,hp⟩ := normalized ha hb hx hs ht p hc hu hv
  obtain ⟨q,hq,hq',he⟩ := h a b X d l c f ha₀ hb₀ h₂ h₃ hp
  exact ⟨q,hq,hq',discrepancy ha₀ hb₀ hA hB (Nat.gcd_pos_of_pos_left B ha) hq he⟩

end A211384Sixth
