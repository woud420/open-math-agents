import A211384Offset19Round

/-!
# The three prime deletions

The argument also works with repeated factors and with composite
factors. At least one cofactor uses the stronger lower bound. Unless
all three cofactors are one modulo six, a second cofactor supplies
the stronger upper bound.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}


variable {p q r P R : ℕ}

def triple (p q r : ℕ) : Finset ℕ := {p*q,p*r,q*r}

private theorem shape (hs : n%6=1) (hn : n=p*q*r) :
    (∃ v ∈ triple p q r, v%6=1) ∧
    ((∀ v ∈ triple p q r, v%6=1) ∨ ∃ u ∈ triple p q r, u%6=5) := by
  have ht : ∀ x y z : Fin 6, x.val*y.val*z.val%6=1 →
      (x.val*y.val%6=1 ∨ x.val*z.val%6=1 ∨ y.val*z.val%6=1) ∧
      ((x.val*y.val%6=1 ∧ x.val*z.val%6=1 ∧ y.val*z.val%6=1) ∨
        x.val*y.val%6=5 ∨ x.val*z.val%6=5 ∨ y.val*z.val%6=5) := by decide
  have h₀ : p%6*(q%6)*(r%6)%6=1 := by
    rw [hn,Nat.mul_mod,Nat.mul_mod p] at hs
    rw [Nat.mul_mod,Nat.mod_mod]
    exact hs
  have h₁ := ht ⟨p%6,by omega⟩ ⟨q%6,by omega⟩ ⟨r%6,by omega⟩ h₀
  dsimp only at h₁
  rw [←Nat.mul_mod,←Nat.mul_mod,←Nat.mul_mod] at h₁
  simpa only [triple,Finset.exists_mem_insert,Finset.mem_singleton,
    Finset.forall_mem_insert,exists_eq_left,forall_eq] using h₁

private theorem factor_bounds {b t s : ℕ} (hb : 2≤b) (ht : 2≤t) (hs : 2≤s)
    (hz : 26≤b*t) (hn : n=b*t*s) :
    b*t∣n ∧ ¬(b*t).Prime ∧ 26≤b*t ∧ b*t+1<n := by
  have hh := Nat.mul_le_mul_left (b*t) hs
  rw [hn]
  exact ⟨dvd_mul_right ..,Nat.not_prime_mul (by omega) (by omega),hz,by omega⟩

private theorem triple_bounds (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (hpq : 26≤p*q) (hpr : 26≤p*r) (hqr : 26≤q*r) (hn : n=p*q*r)
    (hv : v ∈ triple p q r) :
    v∣n ∧ ¬v.Prime ∧ 26≤v ∧ v+1<n := by
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact factor_bounds hp hq hr hpq hn
  · exact factor_bounds hp hr hq hpr (by rw [hn]; ring)
  exact factor_bounds hq hr hp hqr (by rw [hn]; ring)

theorem triple_round (h : Bad n) (he : ¬Earlier n) (hs : n%6=1)
    (hn : n=p*q*r) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (hpq : 26≤p*q) (hpr : 26≤p*r) (hqr : 26≤q*r)
    (hd : d*P=a n) (hR : d%12=R%12)
    (X Z : ℕ → ℕ) (heq : ∀ i ∈ triple p q r, P=X i*a i)
    (hz : ∀ i ∈ triple p q r, Z i∣a i) :
    let S := triple p q r
    let L := S.lcm (fun i => X i*Z i)
    ∃ v ∈ S, v%6=1 ∧ 5≤jump v ∧
      (∀ u ∈ S, round12 L R (X v*(a (v-1)+5))≤X u*hi u 5) ∧
      ((∀ u ∈ S, u%6=1) ∨ ∃ u ∈ S, u%6=5 ∧ 5≤jump (u+1) ∧
        round12 L R (X v*(a (v-1)+5))≤X u*(a (u+1)-5)) := by
  intro S L
  have hb (i : ℕ) (hi : i ∈ S) := triple_bounds hp hq hr hpq hpr hqr hn hi
  have hh := rounded_family h he hs hd hR S X Z heq hz
    (fun i hi => (hb i hi).1) (fun i hi => (hb i hi).2.1)
    (fun i hi => (hb i hi).2.2)
  obtain ⟨⟨v,hv,h₀⟩,h₁⟩ := shape hs hn
  obtain ⟨⟨k,hk⟩,hc,hv₀,hv₁⟩ := hb v hv
  have hv₂ := (oriented h he hs (show n=k*v by rw [hk,mul_comm]) hv₀ hv₁ hc).2.2.1
  have hv₃ : 5≤jump v := (hv₂.resolve_right (by omega)).2.2.1
  have h₂ (u : ℕ) (hu : u ∈ S) : round12 L R (X v*(a (v-1)+5))≤X u*hi u 5 := by
    simpa only [lo,h₀,if_true,L] using hh u hu v hv
  refine ⟨v,hv,h₀,hv₃,h₂,?_⟩
  rcases h₁ with h₁|⟨u,hu,h₁⟩
  · exact Or.inl h₁
  obtain ⟨⟨l,hl⟩,hu₂,hu₀,hu₁⟩ := hb u hu
  have hu₃ := (oriented h he hs (show n=l*u by rw [hl,mul_comm]) hu₀ hu₁ hu₂).2.2.1
  refine Or.inr ⟨u,hu,h₁,(hu₃.resolve_left (by omega)).2.2.1,?_⟩
  simpa only [hi,h₁,if_true] using h₂ u hu

end A211384Offset19
#print axioms A211384Offset19.triple_round
