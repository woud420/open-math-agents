import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_1400 : ∀ n : Fin 100,
    passes (8*(1400+n.val)) && passes (9*(1400+n.val)) := by decide +kernel

theorem sample_1500 : ∀ n : Fin 100,
    passes (8*(1500+n.val)) && passes (9*(1500+n.val)) := by decide +kernel

theorem sample_1600 : ∀ n : Fin 100,
    passes (8*(1600+n.val)) && passes (9*(1600+n.val)) := by decide +kernel

theorem sample_1700 : ∀ n : Fin 100,
    passes (8*(1700+n.val)) && passes (9*(1700+n.val)) := by decide +kernel

theorem sample_1800 : ∀ n : Fin 100,
    passes (8*(1800+n.val)) && passes (9*(1800+n.val)) := by decide +kernel

theorem sample_1900 : ∀ n : Fin 100,
    passes (8*(1900+n.val)) && passes (9*(1900+n.val)) := by decide +kernel

theorem sample_2000 : ∀ n : Fin 100,
    passes (8*(2000+n.val)) && passes (9*(2000+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_1400
