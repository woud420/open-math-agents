import A211384GlobalEvenBound

/-!
# Restrictions at the two neighbours of 101 × 59^k
-/
namespace A211384GreedyTable.Fifth
set_option maxHeartbeats 1000000

private theorem cycle {p d k : ℕ} (hp : 59^d ≡ 1 [MOD p]) :
    101*59^k ≡ 101*59^(k%d) [MOD p] := by
  have h := ((hp.pow (k/d)).mul_left (59^(k%d))).mul_left 101
  rwa [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h

private theorem residues67 : ∀ i : Fin 33,
    (101*59^i.val)%67≠1 ∧ (101*59^i.val)%67≠66 := by decide +kernel

private theorem residues107 : ∀ i : Fin 106,
    ((101*59^i.val)%107=1 → i.val%2=0) ∧
    ((101*59^i.val)%107=106 → i.val%2=1) := by decide +kernel

private theorem period67 {k : ℕ} : (101*59^k)%67≠1 ∧ (101*59^k)%67≠66 := by
  have h := residues67 ⟨k%33,Nat.mod_lt _ (by decide)⟩
  have h₁ := cycle (k:=k) (by decide : 59^33≡1 [MOD 67])
  change 101*59^k%67=101*59^(k%33)%67 at h₁
  rw [h₁]
  exact h

private theorem period107 {k : ℕ} :
    ((101*59^k)%107=1 → k%2=0) ∧ ((101*59^k)%107=106 → k%2=1) := by
  have h := residues107 ⟨k%106,Nat.mod_lt _ (by decide)⟩
  have h₁ := cycle (k:=k) (by decide : 59^106≡1 [MOD 107])
  change 101*59^k%107=101*59^(k%106)%107 at h₁
  have h₂ : k%2=k%106%2 := by omega
  rw [h₁,h₂]
  exact h

private theorem minus_aux {k x : ℕ} (hf : ¬5∣x-1)
    (h₁ : x%30=11 ∧ k%2=0 ∨ x%30=19 ∧ k%2=1) :
    6∣x-1 ∧ k%2=1 ∧ (x-1)%5=3 := by omega

private theorem plus_aux {k x : ℕ} (hf : ¬5∣x+1)
    (h₁ : x%30=11 ∧ k%2=0 ∨ x%30=19 ∧ k%2=1) :
    6∣x+1 ∧ k%2=0 ∧ (x+1)%5=2 := by omega

private theorem no_minus {x p : ℕ} (hp : 1<p) (h : x%p≠1) (hl : 1≤x) : ¬p∣x-1 := by
  intro hd
  have hy := ((Nat.modEq_iff_dvd' hl).mpr hd).symm
  change x%p=1%p at hy
  exact h (hy.trans (Nat.mod_eq_of_lt hp))

private theorem no_plus {x p : ℕ} (hp : 1<p) (h : x%p≠p-1) : ¬p∣x+1 := by
  intro hd
  have h₁ := (hd.modEq_zero_nat).add_right (p-1)
  rw [add_assoc,show 1+(p-1)=p by omega,zero_add] at h₁
  change (x+p)%p=(p-1)%p at h₁
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : p-1<p)] at h₁
  exact h h₁

private theorem step59_aux {k e x : ℕ} (he : 5000000≤e) (hf : ¬5∣e)
    (h : e=x-1 ∨ e=x+1) (h₁ : x%30=11 ∧ k%2=0 ∨ x%30=19 ∧ k%2=1)
    (h₂ : x%67≠1 ∧ x%67≠66)
    (h₃ : (x%107=1 → k%2=0) ∧ (x%107=106 → k%2=1)) :
    6∣e ∧ ¬67∣e ∧ ¬107∣e ∧ (e%5=2 ∨ e%5=3) := by
  rcases h with rfl|rfl
  · obtain ⟨ha,hb,hc⟩ := minus_aux hf h₁
    exact ⟨ha,no_minus (by decide) h₂.1 (by omega),
      no_minus (by decide) (fun h => (by omega : k%2≠0) (h₃.1 h)) (by omega),.inr hc⟩
  obtain ⟨ha,hb,hc⟩ := plus_aux hf h₁
  exact ⟨ha,no_plus (by decide) h₂.2,
    no_plus (by decide) (fun h => (by omega : k%2≠1) (h₃.2 h)),.inl hc⟩

theorem step59 {k e : ℕ} (he : 5000000≤e) (hf : ¬5∣e)
    (h : e=101*59^k-1 ∨ e=101*59^k+1) :
    6∣e ∧ ¬67∣e ∧ ¬107∣e ∧ (e%5=2 ∨ e%5=3) := by
  refine step59_aux (k:=k) he hf h ?_ period67 period107
  have h₀ := cycle (k:=k) (by decide : 59^2≡1 [MOD 30])
  change 101*59^k%30=101*59^(k%2)%30 at h₀
  rw [h₀]
  rcases (by omega : k%2=0 ∨ k%2=1) with h₂|h₂ <;> rw [h₂] <;> decide

#print axioms step59
end A211384GreedyTable.Fifth
