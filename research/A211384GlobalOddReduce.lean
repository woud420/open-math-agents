import A211384GlobalOdd113

/-!
# Factorization forced by the obstruction tables
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem tail {P S D : List ℕ} {m : ℕ}
    (hclosed : closed P S (59^3::73^3::109^3::D)=true)
    (hinit : 1∈S) (hsmall : (S.all fun d => d<5000000)=true)
    (hl : 5000000≤m) (ha : ∀ d∈D, ¬d∣m)
    (hp : ∀ q : ℕ, q.Prime → q∣m → q∈P) :
    ∃ p∈[59,73,109], p^3∣m := by
  by_contra h
  have hw : m∈S := by
    have he := closure hclosed (show 0<m by omega) hinit hp (by
      rw [one_mul]
      intro d hh hd
      rcases List.mem_cons.mp hh with rfl|hv
      · exact h ⟨59,by decide,hd⟩
      rcases List.mem_cons.mp hv with rfl|hv'
      · exact h ⟨73,by decide,hd⟩
      rcases List.mem_cons.mp hv' with rfl|hv''
      · exact h ⟨109,by decide,hd⟩
      exact ha d hv'' hd)
    rwa [one_mul] at he
  exact hl.not_gt (of_decide_eq_true (List.all_eq_true.mp hsmall m hw))

private theorem tail_power {p t : ℕ} {L : List ℕ} (ht : 0<t)
    (hp : ∀ q : ℕ, q.Prime → q∣t → p=q ∨ q∈L)
    (hx : ∀ q∈L, ∀ r∈L, ¬q*r∣t) :
    ∃ k c : ℕ, (c=1 ∨ c∈L) ∧ t=c*p^k := by
  by_cases h : ∀ q, q.Prime → q∣t → q=p
  · obtain ⟨k,hk⟩ := forced_power ht h
    exact ⟨k,1,.inl rfl,by rw [one_mul,hk]⟩
  push Not at h
  obtain ⟨q,hq,hd,hne⟩ := h
  have h₀ := (hp q hq hd).resolve_left (Ne.symm hne)
  obtain ⟨u,hu⟩ := hd
  have h₁ : 0<u := Nat.pos_of_mul_pos_left (by omega : 0<q*u)
  obtain ⟨k,hk⟩ := forced_power (p:=p) h₁ (by
    intro r hr hv
    have h₂ := hp r hr (hv.trans (by rw [hu];exact dvd_mul_left ..))
    exact (h₂.resolve_right (fun h => hx q h₀ r h (by rw [hu];exact Nat.mul_dvd_mul_left _ hv))).symm)
  exact ⟨k,q,.inr h₀,by rw [hu,hk]⟩

private theorem no_forbid {D : List ℕ} {m x : ℕ} (ha : ∀ d∈D, ¬d∣m) (hd : x∣m)
    (hf : (D.any fun d => x%d==0)=true) : False := by
  obtain ⟨d,hh,h⟩ := List.any_eq_true.mp hf
  exact ha d hh ((Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)).trans hd)

private theorem avoid_odd {m : ℕ} (hg : (a m).Coprime 6) :
    ∀ d∈(4001587::oddCuts113), ¬d∣m := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h
  · intro hv
    have h := oddExtra113.2
    rw [readTerm_eq (by decide) (by decide) oddExtra113.1] at h
    exact absurd (Nat.eq_one_of_dvd_coprimes hg (h.trans (term_dvd hv)) (by decide)) (by decide)
  exact avoid (m:=m) oddRead113 (by rwa [one_mul]) d h

theorem shape113 {m : ℕ}
    (hc : closed oddPrimes113 oddStates113 oddEnds113=true)
    (hl : 5000000≤m) (ho : ¬2∣m) (hs : Smooth 113 m) (hg : (a m).Coprime 6) :
    ∃ p∈[59,73,109], ∃ k c : ℕ, 3≤k ∧ (c=1 ∨ c∈allowed113 p) ∧ m=c*p^k := by
  have ha := avoid_odd hg
  have hp (q : ℕ) (hq : q.Prime) (hd : q∣m) : q∈oddPrimes113 :=
    oddPrime113 ⟨q,Nat.lt_succ_of_le (hs q hq hd)⟩ hq (fun h => ho (h.trans hd))
  obtain ⟨p,hp',hd⟩ := tail hc (by decide) oddSmall113 hl ha hp
  obtain ⟨t,ht⟩ := hd
  have ht' : 0<t := Nat.pos_of_mul_pos_left (ht ▸ (show 0<m by omega))
  have h₁ (q : ℕ) (hq : q.Prime) (hd : q∣t) : p=q ∨ q∈allowed113 p := by
    have hq' := hp q hq (hd.trans (by rw [ht];exact dvd_mul_left ..))
    have h := List.all_eq_true.mp (List.all_eq_true.mp oddAllowed113 p hp') q hq'
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    exact h.resolve_right (no_forbid ha (by rw [ht]; exact Nat.mul_dvd_mul_left _ hd))
  have h₂ (q : ℕ) (hq : q∈allowed113 p) (r : ℕ) (hr : r∈allowed113 p) : ¬q*r∣t := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp oddTwice113 p hp') q hq) r hr
    exact fun hd => no_forbid ha (by rw [ht];exact Nat.mul_dvd_mul_left _ hd) h
  obtain ⟨k,c,hc,hk⟩ := tail_power ht' h₁ h₂
  exact ⟨p,hp',3+k,c,by omega,hc,by rw [ht,hk,pow_add,mul_left_comm]⟩

#print axioms shape113
end A211384GreedyTable.Fifth
