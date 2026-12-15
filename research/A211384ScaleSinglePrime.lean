import A211384ScalePowerFloor

/-!
# When the term at the outside prime is itself a prime power

For an odd prime p and 26≤d<p composite write X=a(p), K=a(d),
Y=a(d−1), U=a(dp)/X and G=K−Y. At a least bad dp with
U G≤K the three gcd bounds force an exact equality if X is a prime
power. Indeed gcd(K,X) and gcd(Y,X) are then comparable by
divisibility. Both are at least G and the second one is strictly
larger than G, so the first equals G and divides the second.
Therefore U G=K, X is divisible by G and Y is divisible by q G
where q is the prime base of X.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p q j h C : ℕ}

theorem single_prime (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d<p) (hmin : ¬Earlier (d*p))
    (hg : mult d p*(a d-a (d-1))≤a d)
    (hq : q.Prime) (hx : a p=q^j) :
    let G := a d-a (d-1)
    (a d).gcd (a p)=G ∧ mult d p*G=a d ∧
      q*G∣a (d-1) ∧ q*G∣a p ∧ q∣mult d p-1 := by
  intro G
  obtain ⟨h₀,_,h₁⟩ := low_gcds hu hd hc hp hp' hl.le hmin hg
  change G≤(a d).gcd (a p) at h₀
  change G<(a (d-1)).gcd (a p) at h₁
  have h₂ : 0<G := Nat.sub_pos_of_lt (increasing (show d-1<d by omega))
  have h₃ := Nat.gcd_dvd_right (a d) (a p)
  have h₄ := Nat.gcd_dvd_right (a (d-1)) (a p)
  obtain ⟨i,hi,hi'⟩ := (Nat.dvd_prime_pow hq).mp (h₃.trans (dvd_of_eq hx))
  obtain ⟨l,hl₀,hl'⟩ := (Nat.dvd_prime_pow hq).mp (h₄.trans (dvd_of_eq hx))
  have h₅ : i<l := by
    by_contra! h
    have h₆ : (a (d-1)).gcd (a p)∣(a d).gcd (a p) := by
      rw [hl',hi'];exact pow_dvd_pow q h
    have h₇ := Nat.dvd_sub (h₆.trans (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_left ..)
    exact h₁.not_ge (Nat.le_of_dvd h₂ h₇)
  have h₆ : q*(a d).gcd (a p)∣(a (d-1)).gcd (a p) := by
    rw [hl',hi',←pow_succ'];exact pow_dvd_pow q h₅
  have h₇ := (dvd_mul_left ((a d).gcd (a p)) q).trans h₆
  have h₈ := Nat.dvd_sub (Nat.gcd_dvd_left ..) (h₇.trans (Nat.gcd_dvd_left ..))
  have h₉ := Nat.le_antisymm (Nat.le_of_dvd h₂ h₈) h₀
  have h₁₀ := gcd_floor (by omega : 0<d) hp'.pos
  rw [h₉] at h₁₀ h₆
  have h₁₁ : mult d p*G=a d := Nat.le_antisymm hg h₁₀
  have h₁₂ := h₆.trans (Nat.gcd_dvd_left ..)
  refine ⟨h₉,h₁₁,h₁₂,h₆.trans h₄,?_⟩
  apply Nat.dvd_of_mul_dvd_mul_right h₂
  rw [Nat.sub_mul,one_mul,h₁₁]
  have h₁₃ := increasing (by omega : d-1<d)
  rwa [show a d-G=a (d-1) by unfold G;omega]

theorem single_descent (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hs : C*mult d p*(a d-a (d-1))<a d*(C+h))
    (hq : q.Prime) (hx : a p=q^j)
    (he : ¬q∣a (d-1) ∨ ¬q∣mult d p-1 ∨ mult d p*(a d-a (d-1))≠a d) :
    Earlier (d*p) := by
  by_contra hmin
  have h₀ := (offset_split hu (by omega) hp hp' hy hz hn hc' hv).resolve_right hs.not_ge
  obtain ⟨_,h₁,h₂,_,h₃⟩ := single_prime hu hd hc hp hp' hl hmin h₀ hq hx
  exact he.elim (fun h => h ((dvd_mul_right ..).trans h₂))
    (fun h => h.elim (fun h' => h' h₃) (fun h' => h' h₁))

end A211384Global
#print axioms A211384Global.single_prime
#print axioms A211384Global.single_descent
