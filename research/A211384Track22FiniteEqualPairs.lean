import A211384Track22FiniteScaleRemainder
import A211384Track22FiniteEightMinimum
import A211384Track22FiniteSpanGroupEvenThree

/-!
# Pairing deletions at every least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.removed_top (h : TieLeast p (p*x)) (hx : 0<x)
    (hi : Removed p x i) : p*i<x := by
  have hv := Nat.pos_of_dvd_of_pos hi.dvd hx
  obtain ⟨r,hr,hr',he⟩ := hi
  have ht := h.2 r ⟨hr,Nat.dvd_mul_left_of_dvd (show r∣x from ⟨_,he⟩) _⟩
  rw [he]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hv

theorem Prior.odd_delete_two (h : Prior n) (ht : TieLeast p (p*x))
    (hp : 3≤p) (hx : 0<x) (hn : p*x≤n) (hs : SmallFour (p*x))
    (hi : Removed p x i) (hj : Removed p x j) (hl : i<j) :
    Q p j*Q p i*a i≤a (p*x-1) := by
  have hu := ht.large hs hx hi
  have he := Nat.mul_lt_mul_of_pos_left (ht.removed_top hx hj) (by omega : 0<p)
  rw [Nat.mul_assoc,quot]
  exact h.origin_join (by omega) (by omega) (by omega : 0<p)
    (.inl (odd_prime_not_even ht.1 hp)) (Nat.mul_le_mul_left _ hl.le) (by omega) (by omega)

variable {l : List Nat}

theorem Prior.least_delete_two (h : Prior n) (ht : TieLeast p (p*x))
    (hx : 0<x) (hn : p*x≤n) (hs : SmallFour (p*x))
    (hi : Removed p x i) (hj : Removed p x j) (hl : i<j) :
    Q p j*Q p i*a i≤a (p*x-1) := by
  have hu := ht.large hs hx hi
  have hp := ht.1.large
  by_cases he : p=2
  · subst p
    obtain ⟨r,hr,hr',he⟩ := hj
    have := hr.large
    have := Nat.mul_le_mul_right j (by omega : 3≤r)
    exact h.span_even_double hn (by omega) hl (by omega)
  exact h.odd_delete_two ht (by omega) hx hn hs hi hj hl

variable {l : List Nat}

theorem Prior.least_delete_pairs (h : Prior n) (ht : TieLeast p (p*x))
    (hx : 0<x) (hn : p*x≤n) (hs : SmallFour (p*x))
    (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed p x i)
    (ha : ∀ i∈l, b≤ i) (hb : b<p*x) (hk : l.length≤2*k) :
    fee p l*a b^k≤a (p*x-1)^k := by
  have hp := ht.1.large
  induction k generalizing l with
  | zero =>
    have : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,fee_nil]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    cases l with
    | nil =>
      rw [fee_nil,Nat.one_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (term_mono (by omega)) _) (term_mono (by omega))
    | cons j l =>
      obtain ⟨hj,hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨hbj,ha⟩ := List.forall_mem_cons.mp ha
      cases l with
      | nil =>
        have hu := Nat.le_mul_of_pos_left x (by omega : 0<p)
        have hv := ht.removed_top hx hj
        rw [fee_cons,fee_nil,Nat.mul_one,Nat.mul_left_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (term_mono (by omega)) _)
          (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hbj)) (by rw [quot];exact term_mono (by omega)))
      | cons i l =>
        obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
        obtain ⟨hbi,ha⟩ := List.forall_mem_cons.mp ha
        obtain ⟨hj',ho⟩ := List.pairwise_cons.mp ho
        have hv := h.least_delete_two ht hx hn hs hi hj (hj' i (.head _))
        have hw := ih (List.pairwise_cons.mp ho).2 hl ha (by simp only [List.length_cons] at hk;omega)
        rw [fee_cons,fee_cons]
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul hw
          (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hbi)) hv))

end A211384Rounding
#print axioms A211384Rounding.TieLeast.removed_top
#print axioms A211384Rounding.Prior.odd_delete_two
#print axioms A211384Rounding.Prior.least_delete_two
#print axioms A211384Rounding.Prior.least_delete_pairs
