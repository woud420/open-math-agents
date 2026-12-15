import A211384GlobalOdd131

/-!
# Classifying the odd member before using the mixed residue tables
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem push_gate {m : ℕ} {P S D : List ℕ} (h : gated P S D []=true)
    (h₁ : 1∈S) (hl : 0<m) (hp : ∀ p : ℕ, p.Prime → p∣m → p∈P)
    (ha : ∀ d∈D, ¬d∣m) : m∈S := by
  obtain ⟨v,hv,u,hu,_,hs⟩ := gated_tail h h₁ hl hp (by rwa [one_mul])
  have h₂ : u=1 := by
    by_contra hh
    obtain ⟨p,hq,hd⟩ := Nat.exists_prime_and_dvd hh
    have hx := hs p hq hd
    simp [skipped] at hx
  rw [one_mul,h₂,mul_one] at hu;exact hu.symm ▸ hv

private theorem expand_tail {p c t : ℕ} {P D C : List ℕ}
    (h : C.all (fun x => P.all fun q => p==q || C.contains (x*q) ||
      D.any fun d => (p^3*(x*q))%d==0)=true)
    (hc : c∈C) (ht : 0<t) (hp : ∀ q : ℕ, q.Prime → q∣t → q∈P)
    (ha : ∀ d∈D, ¬d∣p^3*(c*t)) :
    ∃ b∈C, ∃ k : ℕ, c*t=b*p^k := by
  induction t using Nat.strong_induction_on generalizing c with
  | h t ih =>
    by_cases he : t=1
    · exact ⟨c,hc,0,by rw [he,pow_zero]⟩
    obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd he
    have ht' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<q*r)
    have hl : r<t := by have := hq.two_le; nlinarith
    have h₀ := List.all_eq_true.mp (List.all_eq_true.mp h c hc) q (hp q hq ⟨r,hr⟩)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true] at h₀
    have h₁ (x : ℕ) (hx : x.Prime) (hd : x∣r) := hp x hx (hd.trans (by rw [hr];exact dvd_mul_left ..))
    rw [hr] at ha ⊢
    by_cases hq' : p=q
    · subst q
      obtain ⟨b,hb,k,hk⟩ := ih r hl hc ht' h₁ (fun d hd hv => ha d hd
        (by rw [mul_comm p,←mul_assoc c,←mul_assoc];exact dvd_mul_of_dvd_left hv _))
      exact ⟨b,hb,k+1,by rw [mul_comm p,←mul_assoc,hk,pow_succ,mul_assoc]⟩
    rw [←mul_assoc c] at ha ⊢
    have h₂ (d : ℕ) (hd : d∈D) : ¬d∣p^3*(c*q) := fun hv =>
      ha d hd (by rw [←mul_assoc];exact dvd_mul_of_dvd_left hv _)
    have h₃ := h₀.resolve_right (by rintro ⟨d,hd,hv⟩;exact h₂ d hd (Nat.dvd_of_mod_eq_zero hv))
    exact ih r hl (h₃.resolve_left hq') ht' h₁ ha

private theorem exceptional {m e : ℕ} (hm : m∈[11629009,13185521,28241879])
    (hs : Smooth 137 e) (hi : m+1=e ∨ e+1=m) : False := by
  have h₀ : ∀ x∈[11629009,13185521,28241879], ∀ y∈[x-1,x+1],
      let z := y/y.gcd (Nat.factorial 137)
      z≠1 ∧ z.gcd (Nat.factorial 137)=1 := by decide +kernel
  have h₁ := h₀ m hm e (by simp;omega)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁.1
  have h₂ := hs p hp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
  have h₃ := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos h₂)
  exact hp.not_dvd_one (h₁.2 ▸ h₃)

theorem shaped137 {m e : ℕ} (hl : 5000000≤m) (ho : ¬2∣m)
    (hs : Smooth 131 m) (hg : (a m).Coprime 6)
    (he : Smooth 137 e) (hi : m+1=e ∨ e+1=m) :
    ∃ p∈[59,73,109,127], ∃ b∈cof131 p, ∃ k : ℕ, 3≤k ∧ m=b*p^k := by
  have ha : ∀ d∈(4001587::oddD131), ¬d∣m := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd'
    · intro hv
      have h := extraOdd131.2
      rw [readTerm_eq (by decide) (by decide) extraOdd131.1] at h
      exact absurd (Nat.eq_one_of_dvd_coprimes hg (h.trans (term_dvd hv)) (by decide)) (by decide)
    exact avoid (m:=m) readOdd131 (by rwa [one_mul]) d hd'
  have hp (p : ℕ) (hq : p.Prime) (hd : p∣m) : p∈oddP131 :=
    primeOdd131 ⟨p,Nat.lt_succ_of_le (hs p hq hd)⟩ hq (fun h => ho (h.trans hd))
  have h₀ : ∃ p∈[59,73,109,127], p^3∣m := by
    by_contra h
    have h₁ := push_gate oddGate131 (by decide) (by omega : 0<m) hp (by
      intro d hd hv
      rcases List.mem_append.mp hd with hh|hh
      · simp at hh
        rcases hh with rfl|rfl|rfl|rfl
        · exact h ⟨59,by decide,hv⟩
        · exact h ⟨73,by decide,hv⟩
        · exact h ⟨109,by decide,hv⟩
        exact h ⟨127,by decide,hv⟩
      exact ha d hh hv)
    have h₂ := List.all_eq_true.mp terminal131 m h₁
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h₂
    exact exceptional (h₂.resolve_left hl.not_gt) he hi
  obtain ⟨p,hp',t,ht⟩ := h₀
  have ht' : 0<t := Nat.pos_of_mul_pos_left (ht ▸ (show 0<m by omega))
  have hc : 1∈cof131 p := by unfold cof131; split_ifs <;> decide
  obtain ⟨b,hb,k,hk⟩ := expand_tail (List.all_eq_true.mp guarded131 p hp') hc ht'
    (fun q hq hd => hp q hq (hd.trans (by rw [ht];exact dvd_mul_left ..))) (by rwa [one_mul,←ht])
  rw [one_mul] at hk
  exact ⟨p,hp',b,hb,3+k,by omega,by rw [ht,hk,pow_add,mul_left_comm]⟩

#print axioms shaped137
end A211384GreedyTable.Fifth
