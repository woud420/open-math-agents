import A211384Track22FiniteGreedyOriginWideManyThin

/-!
# Deletion families requiring only triple intersection bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem OriginManyDeletes.build (o : OriginManyDeletes p z K)
    (h : Peak p p z) (hz : p<z) (hi : 0< i) (hp : 24*(i*i)≤p) :
    ∃ L,L.card=K.card ∧ OriginManyRows p z i L := by
  have hp' := h.pair.left.large
  have hz' := h.base
  have hn : 0<p*p*z := by positivity
  have hd {r : Nat} (hr : r∈K) : r∣p*p*z :=
    Nat.dvd_mul_left_of_dvd (o.1 r hr).2.2 _
  have he {r : Nat} (hr : r∈K) : 0<p*p*z/r :=
    Nat.div_pos (Nat.le_of_dvd hn (hd hr)) (Nat.zero_lt_of_lt (o.1 r hr).1)
  refine ⟨K.image (fun r=>p*p*z/r),Finset.card_image_of_injOn ?_,
    ?_,?_,?_⟩
  · intro r hr s hs h₁
    change p*p*z/r=p*p*z/s at h₁
    apply Nat.eq_of_mul_eq_mul_left (he hr)
    rw [Nat.div_mul_cancel (hd hr),h₁,Nat.div_mul_cancel (hd hs)]
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨he hr,Nat.div_lt_self hn (o.1 r hr).1,Nat.div_dvd_of_dvd (hd hr)⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h₁,h₂,h₃⟩ := o.1 r hr
    rw [Nat.mul_div_assoc _ h₃]
    have h₄ := Nat.mul_div_cancel' h₃
    have h₅ : Peak p p (r*(z/r)) := by rwa [h₄]
    simpa only [h₄] using h₅.origin_bridge_even (by rwa [h₄]) h₁ hi hp h₂
  · intro x hx y hy w hw hxy hxw hyw
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    exact origin_row_triple hn (o.1 _ hr).2.2 (o.1 _ hs).2.2 (o.1 _ ht).2.2
      (o.2 _ hr _ hs _ ht (by rintro rfl;contradiction)
        (by rintro rfl;contradiction) (by rintro rfl;contradiction))

end A211384Rounding
#print axioms A211384Rounding.OriginManyDeletes.build
