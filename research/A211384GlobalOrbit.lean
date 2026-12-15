import A211384GlobalSieve

/-!
# A certificate of incompatible residue classes for two families

The odd side runs over d p^(3+k), the even side over v times a product
of primes in T whose squares divide v. Each row supplies a modulus and
two sets stable under the appropriate multiplications.
-/
namespace A211384GreedyTable.Fifth

abbrev OrbitRow := ℕ × ℕ × List ℕ × List ℕ

def viableRow (T : List ℕ) (d p : ℕ) (row : OrbitRow) : Bool :=
  let (v,m,X,Y) := row
  X.contains ((d*p^3)%m) && Y.contains (v%m) &&
    (X.all fun x => X.contains ((x*p)%m)) &&
    (Y.all fun y => T.all fun q => !(skipped T v q) || Y.contains ((y*q)%m)) &&
    (X.all fun x => Y.all fun y => (x+1)%m != y && (y+1)%m != x)

def coversRow (S T : List ℕ) (L : List OrbitRow) : Bool :=
  S.all fun v => (v<5000000 && T.all fun q => !(skipped T v q)) || L.any fun r => r.1==v

private theorem odd_orbit {X : List ℕ} {d p m : ℕ}
    (h : (d*p^3)%m∈X) (hc : ∀ x∈X, (x*p)%m∈X) (k : ℕ) :
    (d*p^(3+k))%m∈X := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ,pow_succ,←mul_assoc]
    simpa only [Nat.mod_mul_mod] using hc _ ih

private theorem even_orbit {T Y : List ℕ} {v m t : ℕ}
    (h : v%m∈Y) (hc : ∀ y∈Y, ∀ q∈T, skipped T v q=true → (y*q)%m∈Y)
    (ht : 0<t) (hs : Supp T v t) : (v*t)%m∈Y := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t=1
    · rwa [he,mul_one]
    obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd he
    have h₀ := hs q hq ⟨r,hr⟩
    have h₁ : q∈T := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h₀).1
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<q*r)
    have h₂ := ih r (by have := hq.two_le; nlinarith) hr'
      (fun w hw hv => hs w hw (hv.trans (by rw [hr];exact dvd_mul_left ..)))
    rw [hr,mul_comm q,←mul_assoc]
    simpa only [Nat.mod_mul_mod] using hc _ h₂ _ h₁ h₀

private theorem incompatible {T : List ℕ} {v m d p k t : ℕ} {X Y : List ℕ}
    (hr : viableRow T d p (v,m,X,Y)=true)
    (ht : 0<t) (hs : Supp T v t)
    (hi : d*p^(3+k)+1=v*t ∨ v*t+1=d*p^(3+k)) : False := by
  simp only [viableRow,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at hr
  obtain ⟨⟨⟨⟨hx,hy⟩,hp⟩,hq⟩,hh⟩ := hr
  have h₀ := odd_orbit hx hp k
  have h₁ := even_orbit hy (T:=T)
    (fun y hy q hv h => (hq y hy q hv).resolve_left (by simp [h])) ht hs
  obtain ⟨ha,hb⟩ := hh _ h₀ _ h₁
  rcases hi with he|he
  · apply ha
    rw [Nat.mod_add_mod,he]
  apply hb
  rw [Nat.mod_add_mod,he]

theorem all_incompatible {S T : List ℕ} {d p k t v : ℕ} {L : List OrbitRow}
    (h : coversRow S T L=true) (hr : (L.all (viableRow T d p))=true)
    (hv : v∈S) (he : 5000000≤v*t) (hs : Supp T v t)
    (hi : d*p^(3+k)+1=v*t ∨ v*t+1=d*p^(3+k)) : False := by
  have ht : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<v*t)
  have h₀ := List.all_eq_true.mp h v hv
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',List.any_eq_true,beq_iff_eq] at h₀
  rcases h₀ with ⟨hl,hw⟩|⟨⟨x,m,X,Y⟩,ha,hh⟩
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by intro hh;rw [hh,mul_one] at he;omega : t≠1)
    have h₁ := hs q hq hd
    have h₂ : q∈T := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h₁).1
    exact absurd h₁ (by rw [hw q h₂];decide)
  change x=v at hh
  subst x
  exact incompatible (List.all_eq_true.mp hr _ ha) ht hs hi

#print axioms all_incompatible
end A211384GreedyTable.Fifth
