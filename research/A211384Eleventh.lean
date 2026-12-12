import A211384Seventh

/-!
# Two quotient congruences at the successor of an exceptional prime

Put X=a(p), D=a(p+1)−X, G=gcd(X,D) and d=D/G. The first
quotient m satisfies m(X+D)=G(D²−1). When G⁵ divides X,
G² divides md+1. The second quotient n=(md+1)/G² satisfies
m²n ≡ 1 modulo G². The case m=n=1 would force G²−2 to divide
a power of two, which is impossible for 4 dividing G.
-/

namespace A211384Eleventh
open OMA.S_oeis_a211384

private theorem nontrivial {G X d m n t : ℕ} (hg : 4 ∣ G) (hg0 : 0 < G)
    (hx : X=2^t) (he : m*(X+G*d)=G*((G*d)^2-1)) (hh : m*d+1=G^2*n)
    (hn : 0 < n) (hm : 0 < m) : 1 < m^2*n := by
  by_contra! h
  have hm1 : m = 1 := by
    have := Nat.le_mul_of_pos_right (m^2) hn
    have : m ≤ m^2 := Nat.le_self_pow (by decide) _
    omega
  subst m
  rw [one_pow,one_mul] at h
  rw [show n=1 by omega,mul_one,one_mul] at hh
  have hg4 := Nat.le_of_dvd hg0 hg
  have hd : 1 ≤ (G*d)^2 := by nlinarith [show 1 ≤ G*d by nlinarith]
  rw [one_mul,Nat.mul_sub,mul_one] at he
  have he' : X + G*d + G = G*(G*d)^2 := by
    have := Nat.le_mul_of_pos_right G hd
    omega
  have hs : X + G^5 * 2 = G^5 * G^2 := by
    calc
      _ = X + G*d + G + G^5 * 2 - G^3 := by
        have ht : G*d + G = G^3 := by rw [← mul_add_one,hh]; ring
        omega
      _ = G*(G*d)^2 + G^5 * 2 - G^3 := by rw [he']
      _ = G^5 * G^2 := by
        have heq : G*(G*d)^2 + G^5 * 2 = G^5 * G^2 + G^3 := by
          calc
            _ = G^3 * (d^2 + 2*(d+1)) := by rw [show G^5=G^3*G^2 by ring,← hh]; ring
            _ = G^3 * ((d+1)^2 + 1) := by ring
            _ = _ := by rw [hh]; ring
        omega
  have hfac : G^2 - 2 ∣ 2^t := by
    refine ⟨G^5,?_⟩
    rw [← hx,mul_comm,Nat.mul_sub]
    omega
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfac
  have hi2 : 2 ≤ i := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 1 by omega)
    have := Nat.pow_le_pow_left hg4 2
    omega
  have h4 : 4 ∣ 2^i := Nat.pow_dvd_pow 2 hi2
  have h4' := hg.trans (dvd_pow_self G (by decide : 2 ≠ 0))
  omega

private theorem second {G X d m t : ℕ} (hg : 4 ∣ G) (hg0 : 0 < G)
    (hx : X=2^t) (he : m*(X+G*d)=G*((G*d)^2-1)) (hm : 0 < m)
    (hd : 1 < G*d) (hc : G^5 ∣ X) :
    G^2 * X^3 < 2*(G*d)^7 := by
  obtain ⟨v,hv'⟩ := hc
  let u := G^2*v
  have hu : X = G^3*u := by unfold u; rw [hv']; ring
  have h₁ : m*(G^2*u+d)+1 = G^2*d^2 := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    have ht : 1 ≤ (G*d)^2 := one_le_pow₀ hd.le
    have := Nat.le_mul_of_pos_right G ht
    rw [hu,Nat.mul_sub,mul_one] at he
    have ha : m*(G^3*u+G*d)+G = G*(G*d)^2 := by omega
    calc
      _ = m*(G^3*u+G*d)+G := by ring
      _ = _ := by rw [ha]; ring
  have hn : G^2 ∣ m*d+1 := by
    have hh : m*u*G^2+(m*d+1) = G^2*d^2 := by rw [← h₁]; ring
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp (hh.symm ▸ dvd_mul_right ..)
  obtain ⟨n,hn⟩ := hn
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (show 0 < G^2*n by omega)
  have hv := nontrivial hg hg0 hx he hn hn0 hm
  have hsum : n + m*u = d^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg0 2)
    rw [mul_add,← hn,← h₁]; ring
  have hm2 : m^2*n ≡ 1 [MOD G^2] := by
    have hmn : m*d+1 ≡ 0 [MOD G^2] := Nat.modEq_zero_iff_dvd.mpr ⟨n,hn⟩
    have hmu : n ≡ d^2 [MOD G^2] := by
      rw [← hsum]
      have hmul : G^2 ∣ m*u := dvd_mul_of_dvd_right (dvd_mul_right ..) _
      simpa using (Nat.ModEq.refl n).add (Nat.modEq_zero_iff_dvd.mpr hmul).symm
    have h₂ : (m*d)^2 ≡ 1 [MOD G^2] := by
      have h₃ := hmn.mul_left (m*d)
      rw [mul_add,mul_one,mul_zero,← sq] at h₃
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (m*d))
      rw [add_comm 1]
      exact h₃.trans hmn.symm
    exact (hmu.mul_left (m^2)).trans (by rw [← mul_pow]; exact h₂)
  have hm2' := Nat.le_of_dvd (Nat.sub_pos_of_lt hv) ((Nat.modEq_iff_dvd' hv.le).mp hm2.symm)
  have hmul : m*(X+G*d)+G = G*(G*d)^2 := by
    have : G ≤ G*(G*d)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.mul_sub,mul_one] at he
    omega
  have hx' : m*X < G*(G*d)^2 := by rw [mul_add] at hmul; omega
  have hn' : n * X * G^2 < 2*(G*d)^3 := by
    have hxd : X < (G*d)^3 := by
      have hi := Nat.le_mul_of_pos_left X hm
      have hge : G ≤ G*d := Nat.le_of_dvd (by omega) (dvd_mul_right ..)
      apply (hi.trans_lt hx').trans_le
      rw [pow_succ' _ 2]
      exact Nat.mul_le_mul_right _ hge
    calc
      _ = m*X*d+X := by rw [mul_right_comm, mul_comm n,← hn]; ring
      _ ≤ G*(G*d)^2*d+X := Nat.add_le_add_right (Nat.mul_le_mul_right _ hx'.le) _
      _ = (G*d)^3+X := by ring
      _ < _ := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=G^2)
  calc
    _ ≤ G^2*(m^2*n)*X^3 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = (m*X)^2 * (n*X*G^2) := by ring
    _ < (G*(G*d)^2)^2 * (2*(G*d)^3) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx'.le _))
        (Nat.mul_lt_mul_of_pos_left hn' (by positivity))
    _ = _ := by ring

open A211384Seventh (quotient compare)

theorem bound {t X D : ℕ} (ht : X=2^t) (hD : 1 < D) (h4 : 4 ∣ D) (h4X : 4 ∣ X)
    (hd : X+D ∣ D*(D^2-1)) : X^5 < 16*D^11 := by
  let G := X.gcd D
  have hX : 0 < X := ht ▸ by positivity
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ hX
  have hgd : G ∣ D := Nat.gcd_dvd_right ..
  have hgx : G ∣ X := Nat.gcd_dvd_left ..
  obtain ⟨m,hm,he⟩ := quotient hX hD hd
  change m*(X+D) = G*(D^2-1) at he
  have hx : X < G*D^2 := by
    have h := Nat.le_mul_of_pos_left (X+D) hm
    rw [he,Nat.mul_sub,mul_one] at h
    omega
  have hdc := Nat.le_of_dvd (Nat.mul_pos (show 0 < D by omega)
    (Nat.sub_pos_of_lt (one_lt_pow₀ hD (by decide : 2 ≠ 0)))) hd
  rw [Nat.mul_sub,mul_one,← pow_succ'] at hdc
  change X+D ≤ D^3-D at hdc
  have hd3 : D^3+X < 2*D^3 := by omega
  rw [ht] at hgx
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hgx
  change G = 2^s at hs
  by_cases hc : s*5 ≤ t
  · have hc' : G^5 ∣ X := by rw [hs,ht,← pow_mul]; exact pow_dvd_pow 2 hc
    have hg4 : 4 ∣ G := Nat.dvd_gcd h4X h4
    obtain ⟨d,hde⟩ := hgd
    rw [hde] at he hD hx ⊢
    have h := second hg4 hg ht he hm hD hc'
    calc
      _ = X^2*X^3 := by ring
      _ ≤ (G*(G*d)^2)^2*X^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx.le _)
      _ = (G^2*X^3)*(G*d)^4 := by ring
      _ < (2*(G*d)^7)*(G*d)^4 := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2*(G*d)^11 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hx5 : X ≤ G^5 := by rw [ht,hs,← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rcases le_total (s*3) t with ht3|ht3
  · have hdiv : G^3 ∣ X := by rw [hs,ht,← pow_mul]; exact pow_dvd_pow 2 ht3
    have h := compare hg hgd he hD hdiv dvd_rfl
    have h₁ : G^2*X < 2*D^3 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=G)
      rw [← mul_assoc,← pow_succ']
      exact h.trans (Nat.mul_lt_mul_of_pos_left hd3 hg)
    have h₇ : X^7 < 32*D^15 := by
      calc
        X^7 = X^2*X^5 := by ring
        _ ≤ (G^5)^2*X^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx5 2)
        _ = (G^2*X)^5 := by ring
        _ < (2*D^3)^5 := Nat.pow_lt_pow_left h₁ (by decide)
        _ = _ := by ring
    apply (Nat.pow_lt_pow_iff_left (by decide : 7 ≠ 0)).mp
    calc
      _ = (X^7)^5 := by ring
      _ < (32*D^15)^5 := Nat.pow_lt_pow_left h₇ (by decide)
      _ = 32^5*D^75 := by ring
      _ ≤ 16^7*D^77 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
      _ = _ := by ring
  · have hdiv : X ∣ G^3 := by rw [ht,hs,← pow_mul]; exact pow_dvd_pow 2 ht3
    have h := compare hg hgd he hD dvd_rfl hdiv
    have h₁ := Nat.le_of_dvd (show 0 < D by omega) hgd
    have hx2 : X^2 < 2*D^4 := by
      rw [sq]
      exact h.trans_le (calc
        _ ≤ D*(2*D^3) := Nat.mul_le_mul h₁ hd3.le
        _ = _ := by ring)
    calc
      _ = (X^2)^2*X := by ring
      _ < (2*D^4)^2*X := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hx2 (by decide)) hX
      _ ≤ (2*D^4)^2*D^3 := Nat.mul_le_mul_left _ (by omega)
      _ = 4*D^11 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem jump {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : a p=2^t)
    (hv : IsPrimePow (a (3*p^2))) (hsmall : a (3*p^2)≤8*(a p)^3) :
    (a p)^5 < 16*(a (p+1) - a p)^11 ∧
    (a p)^5 < 16*(A211384Research.modulus (p+1))^11 := by
  obtain ⟨h₁,_,h₂,h₃,_⟩ := A211384Successor.jump hp hp5 ht hv hsmall
  have hd := A211384Prefix.increasing (show p < p+1 by omega)
  have h : (a p)^5 < 16*(a (p+1) - a p)^11 := by
    have hl : p ≤ a p := A211384Prefix.increasing.id_le p
    have ht2 : 2 ≤ t := by
      by_contra! hl'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 1 by omega)
      omega
    apply bound ht (by omega) (by omega) (by rw [ht]; exact Nat.pow_dvd_pow 2 ht2)
    rwa [Nat.add_sub_of_le hd.le]
  have hu := A211384Research.step_bound (p+1) (by omega)
  rw [Nat.add_sub_cancel] at hu
  exact ⟨h,h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩

end A211384Eleventh
