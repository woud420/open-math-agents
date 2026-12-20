import A211384Track22FiniteSquareIntervalsSimul

/-!
# A single interval for all quotients in a prescribed range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.mesh_run (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q) (hk : 0<k) (hl : 2*k<z)
    (hw : k*(w*(meshLength q z d+1)+1)≤q) :
    ∃ x, MeshWindow q z k x ∧ MeshWindow q z k (x+w) ∧ MeshRun k d x (x+w) := by
  obtain ⟨u,hu,ht,hv⟩ := ceil_mul hk (Nat.mul_pos (by omega : 0<q) (by omega : 0<z-1))
  rw [Nat.mul_comm u] at ht hv
  have h₀ : 2*q≤u := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [←Nat.mul_assoc,Nat.mul_comm k,Nat.mul_comm _ q]
    exact Nat.le_trans (Nat.mul_le_mul_left q (by omega : 2*k≤z-1)) ht
  have aux (x : Nat) (hx : u≤x) (hy : x≤u+w*(meshLength q z d+1)) :
      MeshWindow q z k x := by
    refine ⟨by omega,Nat.le_trans ht (Nat.mul_le_mul_left _ hx),?_⟩
    have hi := Nat.mul_le_mul_left k hy
    rw [Nat.mul_add] at hi
    rw [Nat.mul_succ] at hw
    rw [Nat.mul_sub,Nat.mul_one] at hv
    have := Nat.le_mul_of_pos_right q (by omega : 0<z)
    omega
  obtain ⟨x,hx,hy,hs'⟩ := h.window_run hz hb hs hf he hq aux
  exact ⟨x,aux x hx (by omega),aux (x+w) (by omega) hy,hs'⟩

def MeshBlock (q z d w x : Nat) :=
  MeshWindow q z (2*d.factorial) x ∧ MeshWindow q z (2*d.factorial) (x+w) ∧
    ∀ i, 0 < i → i≤d → ∀ t, x≤t → t≤x+w → Q i t=Q i x

theorem Peak.mesh_block (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q) (hl : 4*d.factorial<z)
    (hw : 2*d.factorial*(w*(meshLength q z d+1)+1)≤q) :
    ∃ x, MeshBlock q z d w x := by
  have ht := Nat.factorial_pos d
  obtain ⟨x,hx,hy,hu⟩ := h.mesh_run hz hb hs hf he hq (by omega) (by omega) hw
  refine ⟨x,hx,hy,fun i hi hv=>?_⟩
  have hd := Nat.dvd_factorial hi hv
  exact hu i hi hv (Nat.dvd_mul_left_of_dvd hd 2) (Nat.mul_le_mul_left _ (Nat.le_of_dvd ht hd))

theorem Peak.mesh_block_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q) (hl : 4*d.factorial<z)
    (hw : 2*d.factorial*(w*(meshLength q z d+1)+1)≤q)
    (ht : ∀ x, ¬MeshBlock q z d w x) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨x,hx⟩ := h.mesh_block hz (by omega) hs hf he hq hl hw
  exact ht x hx

end A211384Rounding
#print axioms A211384Rounding.Peak.mesh_run
#print axioms A211384Rounding.Peak.mesh_block
#print axioms A211384Rounding.Peak.mesh_block_descent
