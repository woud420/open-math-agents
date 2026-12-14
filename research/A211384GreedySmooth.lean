import A211384GreedyCompositePower

/-!
# Propagate a finite set of divisibility obstructions through arbitrary factorizations
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def Smooth (b n : ℕ) := ∀ p : ℕ, p.Prime → p∣n → p≤b

theorem Smooth.of_dvd {b d n : ℕ} (h : Smooth b n) (hd : d∣n) : Smooth b d :=
  fun p hp hv => h p hp (hv.trans hd)

theorem prime_three {m : ℕ} (hm : m%4=3) : ∃ p : ℕ, p.Prime ∧ p∣m ∧ p%4=3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,r,h⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
    have hl := hp.two_le
    have hd : p∣m := ⟨r,h⟩
    have h₂ : ¬2∣p := fun e => (show ¬2∣m by omega) (e.trans hd)
    by_cases he : p%4=3
    · exact ⟨p,hp,hd,he⟩
    have hr : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<p*r)
    have hs : r<m := by nlinarith
    rw [h,Nat.mul_mod,show p%4=1 by omega,one_mul,Nat.mod_mod] at hm
    obtain ⟨q,hq,hq',he'⟩ := ih r hs hm
    exact ⟨q,hq,hq'.trans (by rw [h];exact dvd_mul_left ..),he'⟩

def closed (P S D : List ℕ) : Bool :=
  S.all fun s => P.all fun p => (S.contains (s*p) || D.any fun d => s*p%d==0)

theorem close_mul {P S D : List ℕ} (hc : closed P S D=true)
    {s p : ℕ} (hs : s∈S) (hp : p∈P) (ha : ∀ d∈D, ¬d∣s*p) : s*p∈S := by
  simp only [closed,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    List.any_eq_true,beq_iff_eq] at hc
  apply (hc s hs p hp).resolve_right
  rintro ⟨d,hd,he⟩
  exact ha d hd (Nat.dvd_of_mod_eq_zero he)

theorem closure {P S D : List ℕ} (hc : closed P S D=true) {s m : ℕ}
    (hm : 0<m) (hs : s∈S) (hf : ∀ p : ℕ, p.Prime → p∣m → p∈P)
    (ha : ∀ d∈D, ¬d∣s*m) : s*m∈S := by
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases he : m=1
    · simpa [he] using hs
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd he
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<p*r)
    have := hp.two_le
    have hl : r<m := by nlinarith
    have hp' := hf p hp ⟨r,hr⟩
    rw [hr,←mul_assoc] at ha ⊢
    exact ih r hl hr' (close_mul hc hs hp' (fun d hd h => ha d hd (dvd_mul_of_dvd_left h _)))
      (fun q hq hd => hf q hq (hd.trans (by rw [hr];exact dvd_mul_left ..))) ha

def checks (c g : ℕ) (D : List ℕ) : Bool :=
  D.all fun d => (d==47^4 && (g==2 || g==6)) ||
    (0<c*d && c*d≤2500000 && (table5 (c*d)).gcd g != 1)

theorem avoid {c g m : ℕ} {D : List ℕ} (h : checks c g D=true)
    (ha : (a (c*m)).Coprime g) : ∀ d∈D, ¬d∣m := by
  simp only [checks,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,bne_iff_ne] at h
  intro d hd he
  have h₀ := ha.of_dvd_left (term_dvd (Nat.mul_dvd_mul_left c he))
  rcases h d hd with ⟨rfl,hg⟩|⟨⟨hl,hu⟩,hg⟩
  · have h₁ : 2∣a (c*47^4) := (show 2∣6 by decide).trans
      (result.2.trans (term_dvd (dvd_mul_left ..)))
    exact absurd (Nat.eq_one_of_dvd_coprimes h₀ h₁ (by omega)) (by decide)
  rw [table_eq _ hl hu] at hg
  exact hg h₀.gcd_eq_one

#print axioms prime_three
#print axioms closure
#print axioms avoid
end A211384GreedyTable.Fifth
