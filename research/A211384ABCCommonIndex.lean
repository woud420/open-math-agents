import A211384ABCTwoPrimes

/-!
# Adjacent products with a common earlier index

For n = k p and n−1 = (k−1) q, both predecessor indices p−1
and q−1 divide n−k. If the two quotients differ by one, the term
at n−k must equal the lcm of the predecessor terms.
-/

namespace A211384Bridge.TwoPrimes
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC
set_option maxHeartbeats 1200000

theorem tight {Y R U V C : ℕ} (hy : 0<Y) (hv : 0<V) (he : U=V+1)
    (h : (Y+1)*U=(R+1)*V+1) (hc : 0<C) (hb : C<(R+1)*V)
    (hd : Y∣C) (hd' : R∣C) :
    C=Y.lcm R ∧ C=Y*U ∧ C=R*V := by
  obtain ⟨hY,hR⟩ := adjacent hv h he
  have hg := Nat.gcd_pos_of_pos_left R hy
  have he₁ : Y.lcm R=Y*U := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, mul_left_comm,←hR]
  have he₂ : Y*U=R*V := by
    calc
      _ = (Y.gcd R*V)*U := by rw [←hY]
      _ = (Y.gcd R*U)*V := by ring
      _ = _ := by rw [←hR]
  have hh := Nat.lcm_dvd hd hd'
  rw [he₁,he₂] at hh
  have hR₀ : 0<R := by rw [hR]; exact Nat.mul_pos hg (by omega)
  obtain ⟨c,hc₁⟩ := hh
  have hc₀ := Nat.pos_of_mul_pos_left (show 0<R*V*c by omega)
  have hc₂ : c=1 := by
    by_contra hh
    have := Nat.mul_le_mul_left (R*V) (show 2≤c by omega)
    have := Nat.le_mul_of_pos_left V hR₀
    rw [add_mul,one_mul] at hb
    omega
  rw [hc₂,mul_one] at hc₁
  exact ⟨by rw [he₁,he₂,hc₁],hc₁.trans he₂.symm,hc₁⟩

theorem common {p q k n U V : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₃ : 3≤p) (hq₃ : 3≤q) (hk : 2≤k)
    (hn : n=k*p) (hn' : n-1=(k-1)*q)
    (hu : a n=a (n-1)+1) (ha : a n=a p*U) (hb : a (n-1)=a q*V) :
    let Y := a (p-1)
    let R := a (q-1)
    let G := Y.gcd R
    let C := a (n-k)
    (U=V+1 ∧ Y=G*V ∧ R=G*U ∧ C=Y.lcm R ∧ a n=C+U ∧ a (n-1)=C+V ∧
      a k∣U ∧ a (k-1)∣V) ∨
    (V+1+G≤U ∧ G*(Y+1)+Y≤(R-Y)*V) := by
  intro Y R G C
  have hn₀ : k<n := by rw [hn]; exact lt_mul_of_one_lt_right (by omega) hp.one_lt
  have hx : n-k=k*(p-1) := by rw [hn,Nat.mul_sub,mul_one]
  have hx' : n-k=(k-1)*(q-1) := by rw [Nat.mul_sub,mul_one,←hn']; omega
  have hpq : p<q := by
    by_contra! h'
    have h₀ := Nat.mul_le_mul_left (k-1) h'
    rw [←hn',Nat.sub_mul,one_mul,←hn] at h₀
    omega
  have hv := Nat.pos_of_mul_pos_left (show 0<a q*V by rw [←hb]; exact pos _ (by omega))
  have hy : 0<Y := pos _ (by omega)
  have hyr : Y<R := increasing (show p-1<q-1 by omega)
  have hx₀ := OMA.A211384.prime_increment _ hp₃ hp
  have hx₁ := OMA.A211384.prime_increment _ hq₃ hq
  rw [hx₀] at ha
  rw [hx₁] at hb
  have he : (Y+1)*U=(R+1)*V+1 := ha.symm.trans (hu.trans (by rw [hb]))
  rcases (split hy hv he).resolve_right (fun hh => (not_lt_of_gt hyr) hh.1) with ⟨_,h|h⟩
  · obtain ⟨heq,hY,hR⟩ := h
    have hc : C<(R+1)*V := (increasing (show n-k<n-1 by omega)).trans_eq hb
    obtain ⟨hl,hl₁,hl₂⟩ := tight hy hv heq he (pos _ (by omega : 0<n-k)) hc
      (term_dvd (show p-1∣n-k by rw [hx]; exact dvd_mul_left ..))
      (term_dvd (show q-1∣n-k by rw [hx']; exact dvd_mul_left ..))
    have e₁ : a n=C+U := by rw [ha,add_mul,one_mul]; exact congrArg (·+_) hl₁.symm
    have e₂ : a (n-1)=C+V := by rw [hb,add_mul,one_mul]; exact congrArg (·+_) hl₂.symm
    refine .inl ⟨heq,hY,hR,hl,e₁,e₂,?_,?_⟩
    · have hd := term_dvd (show k∣n-k by rw [hx]; exact dvd_mul_right ..)
      have ht := term_dvd (show k∣n by rw [hn]; exact dvd_mul_right ..)
      rw [e₁] at ht
      exact (Nat.dvd_add_right hd).mp ht
    · have hd := term_dvd (show k-1∣n-k by rw [hx']; exact dvd_mul_right ..)
      have ht := term_dvd (show k-1∣n-1 by rw [hn']; exact dvd_mul_right ..)
      rw [e₂] at ht
      exact (Nat.dvd_add_right hd).mp ht
  · exact .inr h

#print axioms common
end A211384Bridge.TwoPrimes
