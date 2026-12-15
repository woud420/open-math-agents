import A211384ScaleUnaligned

/-!
# The small product forces three large gcds

For a least bad dp with p an odd prime and d composite, 26≤d<p,
write K=a(d), Y=a(d−1), G=K−Y, X=a(p), Z=a(p−1), U=a(dp)/X.
If U G≤K then G≤gcd(K,X), G<gcd(K,Z) and G<gcd(Y,X).
The first two gcds are coprime divisors of K, so G²<K.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p : ℕ}

theorem gcd_floor {d p : ℕ} (hd : 0<d) (hp : 0<p) :
    a d ≤ mult d p*(a d).gcd (a p) := by
  have h₀ := pos d hd
  have h₁ : missing (a d) (a p)∣mult d p := by
    apply (lift_iff h₀).mp
    rw [mul_comm,←mult_eq]
    exact term_dvd (dvd_mul_right ..)
  have h₂ := Nat.le_of_dvd (hd.trans_le (mult_lower hp _)) h₁
  have h₃ := Nat.mul_le_mul_right ((a d).gcd (a p)) h₂
  rwa [missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at h₃

theorem predecessor_order (hd : 2≤d) (hl : d≤p) :
    mult (d-1) p < mult d (p-1) := by
  have h₀ := increasing.monotone (show (d-1)*p≤d*(p-1) by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one];omega)
  rw [mult_eq (d-1),mult_eq d] at h₀
  have h₁ := Nat.mul_lt_mul_of_pos_left (increasing (by omega : p-1<p))
    ((show 0<d-1 by omega).trans_le (mult_lower (by omega : 0<p) _))
  exact Nat.lt_of_mul_lt_mul_right (h₁.trans_le h₀)

theorem low_predecessor (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d≤p) (hmin : ¬Earlier (d*p))
    (hg : mult d p*(a d-a (d-1))≤a d) :
    mult d (p-1)<mult d p := by
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : 2≤a d-a (d-1) := by
    by_contra! h
    have h₂ : d<d*p := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
    exact hmin ⟨d,h₂,by omega,hc,by omega,by omega,by omega⟩
  have h₂ := (Nat.mul_le_mul_left (mult d p) h₁).trans hg
  rw [mul_two] at h₂
  have h₃ := (show 0<d by omega).trans_le (mult_lower hp'.pos _)
  have h₄ : ¬a d∣mult d p := fun h => by have := Nat.le_of_dvd h₃ h;omega
  have h₅ := increasing.monotone (show d≤p-1 by
    have : d≠p := fun he => hc (he.symm ▸ hp')
    omega)
  have h₆ := spacing_jump hu (by omega) hp hp' (one_dvd _) (one_dvd _) h₄
  rw [one_mul] at h₆
  have h₇ := h₆.resolve_left (by omega)
  rw [mult_eq d p,mult_eq d (p-1),OMA.A211384.prime_increment p hp hp',mul_add,mul_one] at h₇
  by_contra! h
  have := Nat.mul_le_mul_right (a (p-1)) h
  omega

theorem low_gcds (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d≤p) (hmin : ¬Earlier (d*p))
    (hg : mult d p*(a d-a (d-1))≤a d) :
    let G := a d-a (d-1)
    G ≤ (a d).gcd (a p) ∧ G < (a d).gcd (a (p-1)) ∧
      G < (a (d-1)).gcd (a p) := by
  intro G
  have h₀ := low_predecessor hu hd hc hp hp' hl hmin hg
  have h₁ := predecessor_order (by omega) hl
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : 0<G := Nat.sub_pos_of_lt h₂
  have h₄ := gcd_floor (by omega : 0<d) hp'.pos
  have h₅ := gcd_floor (by omega : 0<d) (by omega : 0<p-1)
  have h₆ := gcd_floor (by omega : 0<d-1) hp'.pos
  have h₇ := (show 0<d by omega).trans_le (mult_lower hp'.pos _)
  have h₈ := Nat.mul_lt_mul_of_pos_right h₀ h₃
  have h₉ := Nat.mul_le_mul_right G (show mult (d-1) p+1≤mult d (p-1) by omega)
  rw [add_mul,one_mul] at h₉
  have h₁₀ : a (d-1)+G=a d := Nat.add_sub_of_le h₂.le
  change mult d p*G≤a d at hg
  exact ⟨Nat.le_of_mul_le_mul_left (hg.trans h₄) h₇,
    Nat.lt_of_mul_lt_mul_left (h₈.trans_le (hg.trans h₅)),
    Nat.lt_of_mul_lt_mul_left (show mult (d-1) p*G<mult (d-1) p*((a (d-1)).gcd (a p)) by omega)⟩

theorem low_square (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d≤p) (hmin : ¬Earlier (d*p))
    (hg : mult d p*(a d-a (d-1))≤a d) :
    (a d-a (d-1))^2<a d := by
  obtain ⟨h₀,h₁,_⟩ := low_gcds hu hd hc hp hp' hl hmin hg
  have h₂ : (a p).Coprime (a (p-1)) := by rw [OMA.A211384.prime_increment p hp hp'];simp
  have h₃ := (h₂.of_dvd_left (Nat.gcd_dvd_right (a d) _)).of_dvd_right
    (Nat.gcd_dvd_right (a d) _)
  have h₄ := Nat.le_of_dvd (pos d (by omega))
    (h₃.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
  rw [sq]
  exact (Nat.mul_lt_mul_of_pos_left h₁
    (Nat.sub_pos_of_lt (increasing (by omega : d-1<d)))).trans_le
    ((Nat.mul_le_mul_right _ h₀).trans h₄)

end A211384Global
#print axioms A211384Global.low_square
