import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_3500 : ∀ n : Fin 100,
    passes (8*(3500+n.val)) && passes (9*(3500+n.val)) := by decide +kernel

theorem sample_3600 : ∀ n : Fin 100,
    passes (8*(3600+n.val)) && passes (9*(3600+n.val)) := by decide +kernel

theorem sample_3700 : ∀ n : Fin 100,
    passes (8*(3700+n.val)) && passes (9*(3700+n.val)) := by decide +kernel

theorem sample_3800 : ∀ n : Fin 100,
    passes (8*(3800+n.val)) && passes (9*(3800+n.val)) := by decide +kernel

theorem sample_3900 : ∀ n : Fin 100,
    passes (8*(3900+n.val)) && passes (9*(3900+n.val)) := by decide +kernel

theorem sample_4000 : ∀ n : Fin 100,
    passes (8*(4000+n.val)) && passes (9*(4000+n.val)) := by decide +kernel

theorem sample_4100 : ∀ n : Fin 100,
    passes (8*(4100+n.val)) && passes (9*(4100+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_3500
