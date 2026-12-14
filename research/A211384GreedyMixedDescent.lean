import A211384GreedyMixedPerm

/-!
# Strict descent to individual factors and pairs in an arbitrary factorization
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem short_product {n b : ℕ} (hu : Bad n) (hb : b∣a (n-1)) {l : Links}
    (hs : Linked n l) (he : index l=n) (hc : Common b l) (hz : surplus l≤b) :
    base l=a (index l) ∧ (∀ w∈l, w.1=w.2+1 ∧ a w.1=a w.2+1) ∧
      ∀ r s : Links, l.Perm (r++s) → base s=a (index s) := by
  have h₀ := (excess hu hb hs he hc).2.resolve_right (by omega)
  have h₁ := (every_offset_one hu hs (dvd_of_eq he) h₀).1
  exact ⟨h₁,fun _ hw => mixed_unit hu hs (dvd_of_eq he) h₁ hw,
    fun _ _ h => tight_subset hu hs (dvd_of_eq he) h₁ h⟩

theorem mixed_descent {n b : ℕ} (hu : Bad n) (hb : b∣a (n-1)) {l : Links}
    (hs : Linked n l) (he : index l=n) (hc : Common b l) (hz : surplus l≤b)
    {w : ℕ × ℕ} (hw : w∈l) (hl : 26≤w.1) (ht : w.1<n) (hn : ¬w.1.Prime) :
    Bad w.1 ∧ Earlier n := by
  obtain ⟨h₁,h₂⟩ := (short_product hu hb hs he hc hz).2.1 w hw
  have h₃ : Bad w.1 := ⟨by omega,hn,by omega,by omega,by rwa [show w.1-1=w.2 by omega]⟩
  exact ⟨h₃,w.1,ht,h₃⟩

theorem mixed_pair {n b p q : ℕ} (hu : Bad n) (hb : b∣a (n-1)) {l : Links}
    (hs : Linked n l) (he : index l=n) (hc : Common b l) (hz : surplus l≤b)
    {r : Links} (h : l.Perm (r++[(q,q-1),(p,p-1)]))
    (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q) (hl : q<p) (hd : q-1∣p-1)
    (ht : q*p<n) (h₀ : 26≤q*p) : Bad (q*p) ∧ Earlier n := by
  have h₁ := (short_product hu hb hs he hc hz).2.2 r _ h
  simp only [base,index,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₁
  rw [←OMA.A211384.prime_increment p (by omega) hp,←OMA.A211384.prime_increment q hq₀ hq] at h₁
  have h₂ : q<q*p := by nlinarith
  have h₃ : ¬(q*p).Prime :=
    fun hx => ((Nat.dvd_prime hx).mp (dvd_mul_right q p)).elim (by omega) (by omega)
  have h₄ : Bad (q*p) :=
    ⟨by omega,h₃,by omega,by omega,product_unit hp hq hq₀ hl hd h₁.symm⟩
  exact ⟨h₄,q*p,ht,h₄⟩

#print axioms short_product
#print axioms mixed_descent
#print axioms mixed_pair
end A211384Greedy
