import A211384UniversalLadder

/-!
# Prime times small prime powers

All cases with exponent two and repeated base up to 23 are excluded.
At the smaller bases the exclusion extends to higher exponents.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth A211384Prong A211384Drop
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {n q k p : ℕ}

def low (p : ℕ) : ℕ := if 19≤p then 9259038 else if 17≤p then 126489
    else if 6≤p then 31622 else if 5≤p then 432 else 108

theorem large_top {z : ℕ} (h : TwoBases p q z) (hn : 8 ≤ p*q*z) (hu : p*q*z ≤ 2^128)
    (hv : mult 2 (p*q*z)=2) (hw : 2 < mult 2 (p*q*z-1)) (hs : p ≤ 4000) :
    low p < top p q z := by
  have h₀ := (top_height h hn hu hv hw).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ladder h hn hu hv hw hs
  unfold low
  split_ifs <;> omega

private theorem impossible {u v c b : ℕ} (hb : c < b) (hd : b ∣ u) (hg : b.gcd v ∣ 4)
    (hu : 0 < u) (h : u ≤ c ∨ (u ≤ 2*c ∧ ¬u.gcd v ∣ 4)) : False := by
  have h₀ := Nat.le_of_dvd hu hd
  rcases h with hh|⟨hh,hh'⟩
  · omega
  have h₁ : b=u := by
    by_contra! he
    have := Nat.le_of_dvd (show 0<u-b by omega) (Nat.dvd_sub hd (dvd_refl b))
    omega
  exact hh' (h₁ ▸ hg)

private theorem short (hp : p.Prime)
    (hs : (p≤23 ∧ k=1) ∨ (p=2 ∧ k≤7) ∨ (p=3 ∧ k≤3) ∨ (p=5 ∧ k≤2)) :
    mult p (p^k) ≤ low p ∨
    (mult p (p^k) ≤ 2*low p ∧ ¬(mult p (p^k)).gcd (mult 2 (p*p^k))∣4) := by
  have hh : p*p^k ≤ 529 := by
    rcases hs with ⟨h,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · rw [pow_one]
      exact Nat.mul_le_mul h h
    · interval_cases k <;> decide
    · interval_cases k <;> decide
    interval_cases k <;> decide
  have ht := pow_pos hp.pos k
  have hi := Nat.mul_pos hp.pos ht
  have h₀ := Nat.le_mul_of_pos_left (p^k) hp.pos
  unfold mult
  rw [←table_eq _ ht (by omega),←table_eq _ hi (by omega),←table_eq _ (by omega) (by omega)]
  rcases hs with ⟨h,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have aux : ∀ r : Fin 24, Nat.Prime r.val →
        table5 (r.val*r.val) / table5 r.val ≤ low r.val ∨
        (table5 (r.val*r.val) / table5 r.val ≤ 2*low r.val ∧
         ¬(table5 (r.val*r.val) / table5 r.val).gcd
           (table5 (2*(r.val*r.val))/table5 (r.val*r.val)) ∣4) := by decide +kernel
    rw [pow_one]
    exact aux ⟨p,by omega⟩ hp
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel
  interval_cases k <;> decide +kernel

theorem no_raised (hp : p.Prime) (hq : q.Prime) (hn : 8 ≤ n) (hu : n ≤ 2^128)
    (hv : mult 2 n=2) (hw : 2 < mult 2 (n-1)) (he : n=p^(k+1)*q)
    (hs : (p≤23 ∧ k=1) ∨ (p=2 ∧ k≤7) ∨ (p=3 ∧ k≤3) ∨ (p=5 ∧ k≤2)) :
    False := by
  rw [show n=p*q*p^k by rw [he,pow_succ];ring] at hn hu hv hw
  have h := raised hp hq k
  exact impossible (large_top h hn hu hv hw (by omega)) (top_dvd ..)
    (top_overlap h hn hv hw) (hp.pos.trans_le (mult_lower h.2.2.1 _)) (short hp hs)

theorem square (hp : p.Prime) (hq : q.Prime) (hn : 8 ≤ n) (hu : n ≤ 2^128)
    (hv : mult 2 n=2) (hw : 2 < mult 2 (n-1)) (he : n=p^2*q) : 23<p := by
  by_contra! h
  exact no_raised (k:=1) hp hq hn hu hv hw he (.inl ⟨h,rfl⟩)

end A211384Universal.Budget
#print axioms A211384Universal.Budget.no_raised
#print axioms A211384Universal.Budget.square
