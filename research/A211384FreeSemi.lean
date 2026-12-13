import A211384PlusOne

/-!
# The normalized predecessor is never semiprime

For p+1=2q at a unit step put X=a(p), Y=X−1 and B=a(p²−1).
The values a((p−1)d)/Y at d=2,q are distinct proper divisors of B/Y.
If B/Y were semiprime, q would be prime and these divisors would
be the two prime factors ℓ < r. The term P=a(p+1) then divides Yr
and exceeds Y, so r divides P. Put E=a(q). The step bound P−X ≤ 3E
rules out r ∤ E, and r ∣ E forces a square equality with X+1=2r.
There are no factorization assumptions on a(p²).
-/

namespace A211384FreeSemi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

private theorem inject {p V : ℕ} (hp : 3 ≤ p) (hB : a (p^2-1) = a (p-1)*V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ f 1 = 1 ∧ f (p+1) = V ∧
      (∀ d, a (d*(p-1)) = a (p-1)*f d) ∧
      (∀ d e, d ∣ e → f d ∣ f e) := by
  have h₀ := positive (p-1) (by omega)
  choose f hf using (fun d : ℕ => term_dvd (dvd_mul_left (p-1) d))
  refine ⟨f,?_,?_,?_,hf,?_⟩
  · intro d e h
    exact Nat.lt_of_mul_lt_mul_left (show a (p-1)*f d < a (p-1)*f e by
      rw [← hf,← hf]
      exact increasing (Nat.mul_lt_mul_of_pos_right h (by omega)))
  · apply Nat.eq_of_mul_eq_mul_left h₀
    rw [← hf,one_mul,mul_one]
  · apply Nat.eq_of_mul_eq_mul_left h₀
    rw [← hf,← show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hB]
  · intro d e h
    apply Nat.dvd_of_mul_dvd_mul_left h₀
    rw [← hf,← hf]
    exact term_dvd (mul_dvd_mul h dvd_rfl)

private theorem middle {l r t : ℕ} (hl : l.Prime) (hr : r.Prime)
    (ht : t ∣ l*r) (h1 : 1 < t) (hu : t < l*r) : t=l ∨ t=r := by
  by_cases h : r ∣ t
  · obtain ⟨k,rfl⟩ := h
    rw [mul_comm l r] at hu ht
    have h₀ := Nat.dvd_of_mul_dvd_mul_left hr.pos ht
    have h₁ := Nat.lt_of_mul_lt_mul_left hu
    rw [((Nat.dvd_prime hl).mp h₀).resolve_right h₁.ne,mul_one]
    exact Or.inr rfl
  have h₂ := (hr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right ht
  exact Or.inl (((Nat.dvd_prime hl).mp h₂).resolve_left h1.ne')

private theorem upper {p q l r : ℕ} (hp : p.Prime) (hq : 5 ≤ q) (h : p+1=2*q)
    (hl : l.Prime) (hr : r.Prime) (hle : l ≤ r)
    (he : a (p^2-1) = a (p-1)*(l*r)) :
    q.Prime ∧ l < r ∧ a (p+1) ∣ a (p-1)*r := by
  obtain ⟨f,hf,hf1,hfp,hval,hf'⟩ := inject (by omega) he
  rw [h] at hfp
  have hs (x : ℕ) (h1 : 1 < x) (h2 : x < 2*q) (h3 : x ∣ 2*q) : f x=l ∨ f x=r := by
    have hh := hf' _ _ h3
    rw [hfp] at hh
    exact middle hl hr hh (hf1 ▸ hf h1) (hfp ▸ hf h2)
  have h1 := hs 2 (by omega) (by omega) (dvd_mul_right ..)
  have h2 := hs q (by omega) (by omega) (dvd_mul_left ..)
  have h3 := hf (show 2 < q by omega)
  have h4 : f q = r := by omega
  refine ⟨?_,by omega,?_⟩
  · by_contra hq'
    obtain ⟨b,hb,hb1,hbq⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 1 < q) hq'
    have hd : ∃ d, 2 < d ∧ d < q ∧ d ∣ q := by
      by_cases hh : 2 < b
      · exact ⟨b,hh,hbq,hb⟩
      have hh' : 2 ∣ q := by simpa [show b=2 by omega] using hb
      obtain ⟨d,hd⟩ := hh'
      exact ⟨d,by omega,by omega,by rw [hd]; exact dvd_mul_left ..⟩
    obtain ⟨d,h2d,hdq,hd⟩ := hd
    have h5 := hs d (by omega) (by omega) (hd.trans (dvd_mul_left ..))
    have h6 := hf h2d
    have h7 := hf hdq
    omega
  · rw [← h4,← hval,h,mul_comm 2 q]
    apply term_dvd
    apply mul_dvd_mul_left
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega

private theorem size {l r s t : ℕ} (hl : l < r) (hr : 1 < r)
    (ht : s*(r-1) ≤ t) (he : t < l*r) : s < r := by
  by_contra! h
  have h1 := Nat.mul_le_mul_right (r-1) h
  have h2 := Nat.mul_le_mul_right r (show l ≤ r-1 by omega)
  rw [mul_comm (r-1)] at h2
  omega

private theorem tiny {v z r : ℕ} (hv : 0 < v) (ht : v < r)
    (h0 : r ∣ z) (h1 : r ∣ z + (v-1)) : v=1 := by
  have hd := (Nat.dvd_add_right h0).mp h1
  by_contra hh
  have := Nat.le_of_dvd (show 0 < v-1 by omega) hd
  omega

theorem force {E X H P K l r : ℕ} (he : 3 ∣ E-1) (he1 : 5 ≤ E)
    (hX : X=K*(E-1)+1) (hK : 2 ≤ K) (hH : 0 < H) (hV : X*H+1 = l*r)
    (hl : l < r) (hr : r.Prime) (hrp : r ∣ P) (hp : E ∣ P)
    (h3 : 3 ∣ P) (hlt : X < P) (hup : P ≤ X+3*E) :
    H=1 ∧ K=2 := by
  have hd : r ∣ X*H+1 := hV.symm ▸ dvd_mul_left ..
  by_cases h : r ∣ E
  · have hrE := Nat.le_of_dvd (show 0 < E by omega) h
    have hs : H*K < r := by
      apply size hl hr.one_lt (t:=X*H) _ (by omega)
      calc
        _ ≤ H*K*(E-1) := Nat.mul_le_mul_left _ (by omega)
        _ = (K*(E-1))*H := by ring
        _ ≤ X*H := Nat.mul_le_mul_right _ (by omega)
    have hk : H*(K-1) = 1 := by
      have hh : H*(K-1) = H*K-H := by rw [Nat.mul_sub,mul_one]
      apply tiny (Nat.mul_pos hH (by omega)) (by omega : H*(K-1) < r) hd
      have hhi : H ≤ H*K := Nat.le_mul_of_pos_right _ (by omega)
      have hki : 0 < H*(K-1) := Nat.mul_pos hH (by omega)
      have hzh : X*H + 1 + (H*(K-1)-1) = E*(H*K) := by
        have h0 : X*H + H*K = E*(H*K)+H := by
          obtain ⟨e,heq⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ E)
          rw [hX,heq,Nat.add_sub_cancel_left]
          ring
        omega
      rw [hzh]
      exact dvd_mul_of_dvd_left h _
    have hH' : H = 1 := by
      have := Nat.le_mul_of_pos_right H (show 0 < K-1 by omega)
      omega
    have hK' : K = 2 := by rw [hH',one_mul] at hk; omega
    exact ⟨hH',hK'⟩
  · have hE3 : Nat.Coprime 3 E := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hP : 3*E ∣ P := hE3.mul_dvd_of_dvd_of_dvd h3 hp
    have hR : r ≠ 3 := by
      intro hR
      rw [hR] at hV hl
      have hD := Nat.mul_le_mul_right (E-1) hK
      have hD' := Nat.le_mul_of_pos_right X hH
      omega
    have hcop : r.Coprime (3*E) :=
      (hr.coprime_iff_not_dvd.mpr (by
        intro hh
        have := (Nat.dvd_prime Nat.prime_three).mp hh
        have := hr.one_lt
        omega)).mul_right (hr.coprime_iff_not_dvd.mpr h)
    have hprod := Nat.le_of_dvd (show 0 < P by omega)
      (hcop.symm.mul_dvd_of_dvd_of_dvd hP hrp)
    have hs : H*(3*E) < r := by
      apply size hl hr.one_lt (t:=X*H) _ (by omega)
      have hg : (3*E)*(r-1) ≤ X := by rw [Nat.mul_sub,mul_one]; omega
      rw [mul_assoc,mul_comm X H]
      exact Nat.mul_le_mul_left H hg
    have hk : H*(P-X) = 1 := by
      have h1 := Nat.mul_le_mul_left H (show P-X ≤ 3*E by omega)
      apply tiny (Nat.mul_pos hH (by omega)) (by omega : H*(P-X) < r) hd
      have h2 : 0 < H*(P-X) := Nat.mul_pos hH (by omega)
      have h3' : X*H + H*(P-X) = P*H := by
        rw [mul_comm H (P-X),← add_mul,Nat.add_sub_of_le hlt.le]
      rw [show X*H+1+(H*(P-X)-1)=P*H by omega]
      exact dvd_mul_of_dvd_left hrp _
    have h₀ := Nat.le_mul_of_pos_left (P-X) hH
    have hh := dvd_mul_of_dvd_right he K
    omega

private theorem sorted {p l r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hl : l.Prime) (hr : r.Prime) (hle : l ≤ r)
    (he : a (p^2-1) = a (p-1)*(l*r)) : False := by
  have hp9 : 9 ≤ p := by
    by_contra! hh
    have hc : ¬ (p^2).Prime := Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
    have h₁ := Nat.pow_le_pow_left hh.le 2
    have h₂ := Nat.pow_le_pow_left hp5 2
    have : p=5 := by
      by_contra hh'
      have h₃ := Nat.pow_le_pow_left (by omega : 6 ≤ p) 2
      have := (A211384Stream.bounded (by omega : 1 < p^2) hc (by omega)).mp hu
      omega
    subst p
    rw [show a (5^2-1)=216 by decide +kernel,show a (5-1)=6 by decide] at he
    have h3 : 3 ∣ l*r := by omega
    have h2 : 2 ∣ l*r := by omega
    rcases Nat.prime_three.dvd_mul.mp h3 with h3|h3 <;>
      rcases Nat.prime_two.dvd_mul.mp h2 with h2|h2 <;>
      simp only [Nat.dvd_prime hl,Nat.dvd_prime hr] at h3 h2 <;>
      (first | omega | (rcases h3 with h3|h3 <;> rcases h2 with h2|h2 <;> subst_vars <;> omega))
  obtain ⟨q,h⟩ : 2 ∣ p+1 := by obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega); omega
  obtain ⟨hq,hlr,hd⟩ := upper hp (by omega) h hl hr hle he
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have hE : 5 ≤ a q := (show 5 ≤ q by omega).trans (increasing.id_le q)
  have hE3 : 3 ∣ a q-1 := by
    rw [hq',Nat.add_sub_cancel]
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
    exact (show 3 ∣ a 2 by decide).trans (term_dvd (by omega))
  have hP3 : 3 ∣ a (p+1) := (show 3 ∣ a 2 by decide).trans (term_dvd ⟨q,h⟩)
  have hPE : a q ∣ a (p+1) := term_dvd (by rw [h]; exact dvd_mul_left ..)
  have hlt := increasing (show p < p+1 by omega)
  have hrp : r ∣ a (p+1) := by
    by_contra hh
    have hdiv := (hr.coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd (positive _ (by omega : 0 < p-1)) hdiv
    omega
  obtain ⟨K,hK⟩ := term_dvd (dvd_mul_left (q-1) 2)
  obtain ⟨L,hL⟩ := term_dvd (dvd_mul_left q 2)
  rw [mul_comm _ L] at hL
  rw [mul_comm _ K] at hK
  have hw := A211384Jump.window hq (by omega) hL hK
  have hX : a p = K*(a q-1)+1 := by
    rw [hp',hq',Nat.add_sub_cancel,← hK,show 2*(q-1)=p-1 by omega]
  have hup : a (p+1) ≤ a p + 3*a q := by
    rw [h,hL]
    obtain ⟨_,_,_,hjump,_⟩ := hw
    have ht := increasing (show 2*(q-1) < p by omega)
    unfold A211384Jump.jump at hjump
    rw [show 2*q-1=p by omega,hK,hq',mul_add K,mul_one] at hjump
    rw [hK] at ht
    rw [hq']
    omega
  obtain ⟨k,w,hk,_,hb,_,ha⟩ := A211384SquareInterval.decomposition hp (by omega) hu
  have hV := Nat.eq_of_mul_eq_mul_left (positive _ (by omega : 0 < p-1)) (hb.symm.trans he)
  obtain ⟨hH,hK'⟩ := force hE3 hE hX hw.1 (by omega) hV hlr hr hrp hPE hP3 hlt hup
  rw [hH,mul_one,← hp',← sq] at ha
  rw [hH,mul_one] at hV
  have hh : 2 ∣ l*r := by rw [← hV,hX,hK']; omega
  have hl2 : l = 2 := by
    rcases Nat.prime_two.dvd_mul.mp hh with h'|h'
    · have := (Nat.dvd_prime hl).mp h'
      omega
    have := (Nat.dvd_prime hr).mp h'
    have := hl.two_le
    omega
  rw [hl2] at hV
  exact A211384PlusOne.not_twice_prime hp (by omega) ha hr hV

theorem not_semiprime {p l r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hl : l.Prime) (hr : r.Prime) :
    a (p^2-1) ≠ a (p-1)*(l*r) := by
  intro he
  rcases le_total l r with h|h
  · exact sorted hp hp5 hu hl hr h he
  rw [mul_comm l r] at he
  exact sorted hp hp5 hu hr hl h he

theorem not_semiprime_multiplier {p l r H : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hl : l.Prime) (hr : r.Prime)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) : a p*H+1 ≠ l*r := by
  intro he
  rw [he] at hb
  exact not_semiprime hp hp5 hu hl hr hb

theorem composite {p V : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p^2-1) = a (p-1)*V) : 1 < V ∧ ¬ V.Prime := by
  obtain ⟨f,hf,hf1,hfp,_,hf'⟩ := inject (by omega) he
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := hodd
  have h1 := hf (show 1 < 2 by omega)
  have h2 := hf (show 2 < p+1 by omega)
  have hd := hf' 2 (p+1) (by omega)
  rw [hfp] at hd
  refine ⟨by omega,?_⟩
  intro h
  have := (Nat.dvd_prime h).mp hd
  omega

theorem at_least_three {p V : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (he : a (p^2-1) = a (p-1)*V) :
    ∃ l r s : ℕ, l.Prime ∧ r.Prime ∧ s.Prime ∧ l*r*s ∣ V := by
  obtain ⟨hv,hv'⟩ := composite hp hp5 he
  obtain ⟨l,hl,l',hl'⟩ := Nat.exists_prime_and_dvd hv.ne'
  have hl1 : 1 < l' := by
    by_contra! h
    interval_cases l' <;> simp_all
  obtain ⟨r,hr,s,hs⟩ := Nat.exists_prime_and_dvd hl1.ne'
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [mul_one] at hs
    rw [hl', hs] at he
    exact not_semiprime hp hp5 hu hl hr he
  obtain ⟨t,ht,hdt⟩ := Nat.exists_prime_and_dvd hs1
  exact ⟨l,r,t,hl,hr,ht,by rw [hl',hs,← mul_assoc]; exact mul_dvd_mul_left _ hdt⟩

end A211384FreeSemi
