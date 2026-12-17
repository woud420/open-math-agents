import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1827456 through 1919615
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_4759 : window 4759 8 1988700000 := by decide +kernel
private theorem piece_4767 : window 4767 8 1988700000 := by decide +kernel
private theorem piece_4775 : window 4775 8 1988700000 := by decide +kernel
private theorem piece_4783 : window 4783 8 1988700000 := by decide +kernel
private theorem piece_4791 : window 4791 8 1988700000 := by decide +kernel
private theorem piece_4799 : window 4799 8 1988700000 := by decide +kernel
private theorem piece_4807 : window 4807 8 1988700000 := by decide +kernel
private theorem piece_4815 : window 4815 8 1988700000 := by decide +kernel
private theorem piece_4823 : window 4823 8 1988700000 := by decide +kernel
private theorem piece_4831 : window 4831 8 1988700000 := by decide +kernel
private theorem piece_4839 : window 4839 8 1988700000 := by decide +kernel
private theorem piece_4847 : window 4847 8 1988700000 := by decide +kernel
private theorem piece_4855 : window 4855 8 1988700000 := by decide +kernel
private theorem piece_4863 : window 4863 8 1988700000 := by decide +kernel
private theorem piece_4871 : window 4871 8 1988700000 := by decide +kernel
private theorem piece_4879 : window 4879 8 1988700000 := by decide +kernel
private theorem piece_4887 : window 4887 8 1988700000 := by decide +kernel
private theorem piece_4895 : window 4895 8 1988700000 := by decide +kernel
private theorem piece_4903 : window 4903 8 1988700000 := by decide +kernel
private theorem piece_4911 : window 4911 8 1988700000 := by decide +kernel
private theorem piece_4919 : window 4919 8 1988700000 := by decide +kernel
private theorem piece_4927 : window 4927 8 1988700000 := by decide +kernel
private theorem piece_4935 : window 4935 8 1988700000 := by decide +kernel
private theorem piece_4943 : window 4943 8 1988700000 := by decide +kernel
private theorem piece_4951 : window 4951 8 1988700000 := by decide +kernel
private theorem piece_4959 : window 4959 8 1988700000 := by decide +kernel
private theorem piece_4967 : window 4967 8 1988700000 := by decide +kernel
private theorem piece_4975 : window 4975 8 1988700000 := by decide +kernel
private theorem piece_4983 : window 4983 8 1988700000 := by decide +kernel
private theorem piece_4991 : window 4991 8 1988700000 := by decide +kernel

theorem strip_4759 : window 4759 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_4759 (window.add piece_4767 piece_4775))
    (window.add (window.add piece_4783 piece_4791)
    (window.add piece_4799 piece_4807)))
    (window.add (window.add (window.add piece_4815 piece_4823)
    (window.add piece_4831 piece_4839))
    (window.add (window.add piece_4847 piece_4855)
    (window.add piece_4863 piece_4871))))
    (window.add (window.add (window.add piece_4879 (window.add piece_4887 piece_4895))
    (window.add (window.add piece_4903 piece_4911)
    (window.add piece_4919 piece_4927)))
    (window.add (window.add (window.add piece_4935 piece_4943)
    (window.add piece_4951 piece_4959))
    (window.add (window.add piece_4967 piece_4975)
    (window.add piece_4983 piece_4991)))))

end A211384Bit19
#print axioms A211384Bit19.strip_4759
