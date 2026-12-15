import A211384GreedyOddMember

/-!
# A restriction on the small prime factors of a single index

For each candidate prime p, a row records an allowed superset of the
primes q that can occur with p. Each omitted pair is verified against
a divisor term. The search works on distinct factors and therefore
allows arbitrary multiplicities and arbitrary additional large primes.
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth Finset
set_option maxHeartbeats 3000000

abbrev Row := ℕ × ℕ

def absent (g i : ℕ) : Bool :=
  decide (0 < i ∧ i ≤ 2500000) && (table5 i).gcd g != 1

def admits (r t : Row) : Bool := r.2.testBit t.1

def verified (c g : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => rs.all (fun t => admits r t || absent g (c*(r.1*t.1))) && verified c g rs

def search : ℕ → ℕ → List Row → Bool
  | 0, _, rs => rs.isEmpty
  | _+1, 0, rs => rs.isEmpty
  | _+1, _+1, [] => true
  | f+1, k+1, r :: rs =>
    decide (rs.length ≤ k) || (search f k (rs.filter (admits r)) && search f (k+1) rs)

def hasPrime (rs : List Row) (p : ℕ) : Bool := rs.any (fun t => t.1 == p)

def reject (p : ℕ) : Bool :=
  decide (p ≤ 1) || [2,3,5,7,11,13,17,19,23,29,31,37].any
    (fun q => decide (1 < q ∧ q < p) && p % q == 0)

theorem reject_false {p : ℕ} (hp : p.Prime) : reject p=false := by
  rw [← Bool.not_eq_true]
  simp only [reject,Bool.or_eq_true, List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  rintro (h | ⟨q,_,⟨hq,hq'⟩,h⟩)
  · exact hp.two_le.not_gt (by omega)
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with hh|hh <;> omega

def covers (rs : List Row) (c g L : ℕ) : Bool :=
  (List.range (L+1)).all (fun p => reject p || absent g (c*p) || hasPrime rs p)

def upto (m L : ℕ) : Finset ℕ := m.primeFactors.filter (fun p => p ≤ L)

def active (S : Finset ℕ) (rs : List Row) := ∀ p∈S, ∃ r∈rs, r.1=p

def possible (c g : ℕ) (S : Finset ℕ) :=
  ∀ p∈S, ∀ q∈S, p≠q → ¬absent g (c*(p*q))=true

variable {c g m L f k : ℕ} {S : Finset ℕ} {R : List Row}

theorem available (ha : (a (c*m)).Coprime g) {d : ℕ} (hd : d ∣ m) :
    ¬absent g (c*d)=true := by
  simp only [absent,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  rintro ⟨⟨hl,hu⟩,h⟩
  rw [table_eq _ hl hu] at h
  exact h (ha.of_dvd_left (term_dvd (Nat.mul_dvd_mul_left c hd))).gcd_eq_one

theorem possible_upto (ha : (a (c*m)).Coprime g) : possible c g (upto m L) := by
  intro p hp q hq h
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  obtain ⟨hq',hf,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact available ha (((Nat.coprime_primes hp' hq').mpr h).mul_dvd_of_dvd_of_dvd hd hf)

theorem active_upto (ha : (a (c*m)).Coprime g) (hc : covers R c g L=true) :
    active (upto m L) R := by
  intro p hp
  obtain ⟨h,hL⟩ := mem_filter.mp hp
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp h
  have h₀ := List.all_eq_true.mp hc p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, reject_false hp', hasPrime,
    List.any_eq_true,beq_iff_eq] at h₀
  exact h₀.resolve_left (not_or.mpr ⟨by decide, available ha hd⟩)

theorem active_card (h : active S R) : S.card ≤ R.length := by
  have hs : S ⊆ (R.map Prod.fst).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr (h p hp))
  exact (card_le_card hs).trans ((List.toFinset_card_le _).trans (List.length_map ..).le)

theorem active_empty (h : active S R) (he : R.isEmpty=true) : S.card=0 := by
  have := active_card h
  simp [List.isEmpty_iff.mp he] at this
  simp [this]

theorem verified_mono (hc : verified c g R=true) (h : Row → Bool) :
    verified c g (R.filter h)=true := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    rw [verified,Bool.and_eq_true] at hc
    rw [List.filter_cons]
    split
    · rw [verified,Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr fun t ht => List.all_eq_true.mp hc.1 t
        (List.mem_filter.mp ht).1, ih hc.2⟩
    exact ih hc.2

theorem search_sound (hc : verified c g R=true) (hs : search f k R=true)
    (h₀ : possible c g S) (h₁ : active S R) : S.card ≤ k := by
  induction f generalizing S k R with
  | zero => rw [search] at hs; rw [active_empty h₁ hs];omega
  | succ f ih =>
    cases k with
    | zero => rw [search] at hs;exact le_of_eq (active_empty h₁ hs)
    | succ k =>
      cases R with
      | nil => exact (active_card h₁).trans (by simp)
      | cons r rs =>
        rw [verified,Bool.and_eq_true] at hc
        rw [search,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hs
        rcases hs with h|⟨h,h'⟩
        · exact (active_card h₁).trans (by simp;omega)
        by_cases hr : r.1∈S
        · rw [←card_erase_add_one hr]
          apply Nat.succ_le_succ
          refine ih (verified_mono hc.2 _) h ?_ ?_
          · exact fun p hp q hq => h₀ p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
          intro p hp
          obtain ⟨hne,hp'⟩ := mem_erase.mp hp
          obtain ⟨t,ht,ht'⟩ := h₁ p hp'
          rcases List.mem_cons.mp ht with rfl|ht
          · exact (hne ht'.symm).elim
          have hx := List.all_eq_true.mp hc.1 t ht
          rw [Bool.or_eq_true] at hx
          refine ⟨t,List.mem_filter.mpr ⟨ht,hx.resolve_right ?_⟩,ht'⟩
          rw [ht']
          exact h₀ _ hr _ hp' (Ne.symm hne)
        apply (ih hc.2 h' h₀ _).trans le_rfl
        intro p hp
        obtain ⟨t,ht,ht'⟩ := h₁ p hp
        rcases List.mem_cons.mp ht with rfl|ht
        · exact (hr (ht'.symm ▸ hp)).elim
        exact ⟨t,ht,ht'⟩

theorem limit (ha : (a (c*m)).Coprime g) (hc : covers R c g L=true)
    (hv : verified c g R=true) (hs : search f k R=true) : (upto m L).card ≤ k :=
  search_sound hv hs (possible_upto ha) (active_upto ha hc)

end A211384Universal
#print axioms A211384Universal.limit
