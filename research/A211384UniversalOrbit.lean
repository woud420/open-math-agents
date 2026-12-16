import A211384UniversalPrevious
import A211384GlobalOrbit

/-!
# Checking mixed powers one below a multiple of six

We first isolate the possible prime factors of n/6 by two tests.
One uses the known divisor terms of n. The other uses whether a
mixed power can be −1 modulo the candidate prime. After the sieve
we check incompatible residue sets with unrestricted exponents.
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384GreedyTable.Fifth A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {c p r k v m u g q d : ℕ} {P S D T : List ℕ}

def noRoot (c r q : ℕ) : Bool :=
  decide (1 < q) && r^(q-1)%q == 1 &&
    (List.range (q-1)).all (fun i => (c*r^i+1)%q != 0)

theorem noRoot_false (hd : q∣c*r^k+1) : ¬noRoot c r q = true := by
  simp only [noRoot, Bool.and_eq_true, beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    bne_iff_ne]
  rintro ⟨⟨h₀,h₁⟩,h₂⟩
  have hr : r^(q-1) ≡ 1 [MOD q] := h₁.trans (Nat.mod_eq_of_lt h₀).symm
  have h := ((hr.pow (k/(q-1))).mul_left (r^(k%(q-1)))).mul_left c
  rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h
  exact h₂ _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    ((h.add_right 1).symm.trans hd.modEq_zero_nat)

def roots (c r g : ℕ) (P : List ℕ) : Bool :=
  (List.range 751).all fun q =>
    !A211384GreedyTable.prime q || q==2 || P.contains q ||
      (table5 (6*q)).gcd g != 1 || noRoot c r q

theorem root_support (hc : roots c r g P=true) (hn : c*r^k+1=6*m)
    (ha : (a (6*m)).Coprime g) (hs : Smooth 750 (6*m)) (ho : ¬2∣m)
    (hq : q.Prime) (hd : q∣m) : q∈P := by
  have hd' := hd.trans (dvd_mul_left m 6)
  have h₀ := hs q hq hd'
  have h₁ := hq.two_le
  have h₂ := List.all_eq_true.mp hc q (List.mem_range.mpr (by omega))
  rw [(A211384GreedyTable.prime_iff (by omega)).mpr hq,table_eq _ (by omega) (by omega)] at h₂
  have h₃ := (ha.of_dvd_left (term_dvd (Nat.mul_dvd_mul_left 6 hd))).gcd_eq_one
  have h₄ := noRoot_false (hn.symm ▸ hd' : q∣c*r^k+1)
  simpa [h₃,h₄,show q≠2 from fun h => ho (h ▸ hd)] using h₂

def plusRow (T : List ℕ) (c p : ℕ) (row : OrbitRow) : Bool :=
  let (v,j,X,Y) := row
  X.contains ((c*p^3)%j) && Y.contains ((6*v)%j) &&
    (X.all fun x => X.contains ((x*p)%j)) &&
    (Y.all fun y => T.all fun q => !(skipped T v q) || Y.contains ((y*q)%j)) &&
    (X.all fun x => Y.all fun y => (x+1)%j != y)

def plusCover (S T : List ℕ) (L : List OrbitRow) : Bool :=
  S.all fun v => (6*v<5000000 && T.all fun q => !(skipped T v q)) || L.any fun r => r.1==v

private theorem closed_powers {X : List ℕ} {x j : ℕ} (h : x%j∈X)
    (hx : ∀ y∈X,(y*p)%j∈X) : (x*p^k)%j∈X := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,←mul_assoc]
    simpa only [Nat.mod_mul_mod] using hx _ ih

private theorem closed_tail {Y : List ℕ} {j : ℕ} (h : (6*v)%j∈Y)
    (hy : ∀ y∈Y, ∀ q∈T, skipped T v q=true → (y*q)%j∈Y)
    (hu : 0<u) (hs : Supp T v u) : (6*(v*u))%j∈Y := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases he : u=1
    · rwa [he,mul_one]
    obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd he
    have h₀ := hs q hq ⟨r,hr⟩
    have h₁ := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h₀).1
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<q*r)
    have h₂ := ih r (by have := hq.two_le;nlinarith) hr'
      (fun w hw hd => hs w hw (hd.trans (by rw [hr];exact dvd_mul_left ..)))
    rw [hr,mul_comm q,←mul_assoc,←mul_assoc]
    simpa only [Nat.mod_mul_mod,mul_assoc] using hy _ h₂ _ h₁ h₀

private theorem impossible {X Y : List ℕ} {j : ℕ}
    (hr : plusRow T c p (v,j,X,Y)=true) (hu : 0<u) (hs : Supp T v u)
    (hn : c*p^(3+k)+1=6*(v*u)) : False := by
  simp only [plusRow,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at hr
  obtain ⟨⟨⟨⟨hx,hy⟩,hp⟩,hq⟩,hh⟩ := hr
  have h₀ : (c*p^(3+k))%j∈X := by
    rw [pow_add,←mul_assoc]; exact closed_powers hx hp
  have h₁ := closed_tail hy (T:=T)
    (fun y hy q hv h => (hq y hy q hv).resolve_left (by simp [h])) hu hs
  apply hh _ h₀ _ h₁
  rw [Nat.mod_add_mod,hn]

structure Ready (c p r g : ℕ) (P S D T : List ℕ) (L : List OrbitRow) : Prop where
  roots_ok : roots c r g P=true
  initial : 1∈S
  check : checks 6 g D=true
  gate : gated P S D T=true
  cover : plusCover S T L=true
  rows : (L.all (plusRow T c p))=true
  divisor : 0 < p^3 ∧ p^3 ≤ 2500000 ∧ 0 < c*p^2 ∧ c*p^2 ≤ 2500000 ∧
    g∣(table5 (p^3)).lcm (table5 (c*p^2))

theorem Ready.exclude {L : List OrbitRow} {n e : ℕ}
    (h : Ready c p r g P S D T L) (hk : 3≤k)
    (hn : n=c*p^k+1) (he : p^k=r^e)
    (ha : (a n).Coprime (a (n-1))) (hl : 5000000≤n)
    (hs : Smooth 750 n) (h₆ : n%12=6) : False := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h.divisor
  rw [table_eq _ h₀ h₁,table_eq _ h₂ h₃] at h₄
  have hg := ha.of_dvd_right (show g∣a (n-1) by
    rw [hn,Nat.add_sub_cancel]
    exact h₄.trans (Nat.lcm_dvd (term_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hk) c))
      (term_dvd (Nat.mul_dvd_mul_left c (pow_dvd_pow _ (by omega))))))
  obtain ⟨m,h₅⟩ := (show 6∣n by omega)
  rw [h₅] at hl hs hg h₆ hn
  have hp : ∀ q : ℕ,q.Prime → q∣m → q∈P := fun _ =>
    root_support h.roots_ok (k:=e) (by rw [←he,hn]) hg hs (by omega)
  obtain ⟨v,hv,u,ht,_,ht'⟩ := gated_tail h.gate h.initial (by omega : 0 < m) hp
    (by rw [one_mul];exact avoid h.check hg)
  rw [one_mul] at ht
  rw [ht] at hl hn
  have hc := List.all_eq_true.mp h.cover v hv
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',List.any_eq_true,beq_iff_eq] at hc
  rcases hc with ⟨hb,hw⟩|⟨⟨x,j,X,Y⟩,hx,hh⟩
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by intro hh;rw [hh,mul_one] at hl;omega : u≠1)
    have h₆' := ht' q hq hd
    exact absurd h₆' (by rw [hw q (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h₆').1)];decide)
  change x=v at hh
  subst x
  exact impossible (k:=k-3) (List.all_eq_true.mp h.rows _ hx)
    (by by_contra! h;rw [show u=0 by omega] at hl;simp at hl) ht'
    (by rw [Nat.add_sub_of_le hk,hn])

end A211384Universal
#print axioms A211384Universal.Ready.exclude
