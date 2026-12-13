import A211384ABCCommonRange

/-!
# Consecutive quotients force two factorizations of one less than a prime power

If a(n) is a prime power here, a(p)=r^j and U=r^h.
The equality a(p)−1=G(U−1) forces h∣j, every factor of a(k−1)
to divide U−1, and a(q) to be a geometric sum in U. Also
a(q−1)=U G is divisible by the full power r^h, with r not dividing G.
-/

namespace A211384Bridge.TwoPrimes
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

theorem exact_factor {p q k n U V r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₃ : 3≤p) (hq₃ : 3≤q) (hk : 2≤k)
    (hn : n=k*p) (hn' : n-1=(k-1)*q)
    (hu : a n=a (n-1)+1) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (he : U=V+1) (hr : r.Prime) (has : a n=r^s) :
    ∃ h j G, 0<h ∧ 0<j ∧ h∣j ∧ h+j=s ∧ U=r^h ∧ a p=r^j ∧
      a (p-1)=G*(U-1) ∧ a (q-1)=G*U ∧ a q=G*U+1 ∧
      ¬r∣G ∧ a k∣U ∧ a (k-1)∣U-1 := by
  have hv := Nat.pos_of_mul_pos_left (show 0<a q*V by rw [←hb];exact pos _ (by
    have : 1<n := by rw [hn]; exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p (by omega))
    omega))
  let G := (a (p-1)).gcd (a (q-1))
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  obtain ⟨_,hY,hR,_,_,_,hd,hd'⟩ := (common hp hq hp₃ hq₃ hk hn hn' hu ha hb).resolve_right
    (by change ¬(V+1+G≤U ∧ _);omega)
  have hx := OMA.A211384.prime_increment p hp₃ hp
  have hz := OMA.A211384.prime_increment q hq₃ hq
  have hh : U∣r^s := by rw [←has,ha];exact dvd_mul_left ..
  have hj : a p∣r^s := by rw [←has,ha];exact dvd_mul_right ..
  obtain ⟨h,_,hu'⟩ := (Nat.dvd_prime_pow hr).mp hh
  obtain ⟨j,_,hj'⟩ := (Nat.dvd_prime_pow hr).mp hj
  have hh₀ : 0<h := by
    by_contra! h'
    rw [show h=0 by omega,pow_zero] at hu'; omega
  have hj₀ : 0<j := by
    have hp₀ : p≤a p := increasing.id_le p
    by_contra! h'
    rw [show j=0 by omega,pow_zero] at hj';omega
  have hsj : h+j=s := by
    apply (pow_right_strictMono₀ hr.one_lt).injective
    dsimp only
    rw [pow_add,←hu',←hj',mul_comm,←ha,has]
  have hV : V=U-1 := by omega
  have hdv : r^h-1∣r^j-1 := by
    rw [←hu',←hj',hx,Nat.add_sub_cancel,←hV,hY]
    exact dvd_mul_left ..
  have he' := Nat.pow_sub_one_gcd_pow_sub_one r h j
  rw [Nat.gcd_eq_left hdv] at he'
  have hhj : h=h.gcd j := by
    apply (pow_right_strictMono₀ hr.one_lt).injective
    dsimp only
    have := Nat.one_le_pow h r hr.pos
    have := Nat.one_le_pow (h.gcd j) r hr.pos
    omega
  have hnG : ¬r∣G := by
    intro hdg
    have h₁ := hdg.trans (Nat.gcd_dvd_left (a (p-1)) (a (q-1)))
    have h₂ : r∣a p := by rw [hj'];exact dvd_pow_self r hj₀.ne'
    rw [hx,Nat.dvd_add_right h₁] at h₂
    exact hr.not_dvd_one h₂
  refine ⟨h,j,G,hh₀,hj₀,hhj.symm ▸ Nat.gcd_dvd_right h j,hsj,hu',hj',?_,hR,?_,hnG,hd,?_⟩
  · rw [←hV];exact hY
  · exact hz.trans (congrArg (·+1) hR)
  · rw [←hV];exact hd'

#print axioms exact_factor
end A211384Bridge.TwoPrimes
