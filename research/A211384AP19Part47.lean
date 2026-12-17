import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 352500 through 359999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_11750 : window 11750 5 := by decide +kernel
private theorem sub_11755 : window 11755 5 := by decide +kernel
private theorem sub_11760 : window 11760 5 := by decide +kernel
private theorem sub_11765 : window 11765 5 := by decide +kernel
private theorem sub_11770 : window 11770 5 := by decide +kernel
private theorem sub_11775 : window 11775 5 := by decide +kernel
private theorem sub_11780 : window 11780 5 := by decide +kernel
private theorem sub_11785 : window 11785 5 := by decide +kernel
private theorem sub_11790 : window 11790 5 := by decide +kernel
private theorem sub_11795 : window 11795 5 := by decide +kernel
private theorem sub_11800 : window 11800 5 := by decide +kernel
private theorem sub_11805 : window 11805 5 := by decide +kernel
private theorem sub_11810 : window 11810 5 := by decide +kernel
private theorem sub_11815 : window 11815 5 := by decide +kernel
private theorem sub_11820 : window 11820 5 := by decide +kernel
private theorem sub_11825 : window 11825 5 := by decide +kernel
private theorem sub_11830 : window 11830 5 := by decide +kernel
private theorem sub_11835 : window 11835 5 := by decide +kernel
private theorem sub_11840 : window 11840 5 := by decide +kernel
private theorem sub_11845 : window 11845 5 := by decide +kernel
private theorem sub_11850 : window 11850 5 := by decide +kernel
private theorem sub_11855 : window 11855 5 := by decide +kernel
private theorem sub_11860 : window 11860 5 := by decide +kernel
private theorem sub_11865 : window 11865 5 := by decide +kernel
private theorem sub_11870 : window 11870 5 := by decide +kernel
private theorem sub_11875 : window 11875 5 := by decide +kernel
private theorem sub_11880 : window 11880 5 := by decide +kernel
private theorem sub_11885 : window 11885 5 := by decide +kernel
private theorem sub_11890 : window 11890 5 := by decide +kernel
private theorem sub_11895 : window 11895 5 := by decide +kernel
private theorem sub_11900 : window 11900 5 := by decide +kernel
private theorem sub_11905 : window 11905 5 := by decide +kernel
private theorem sub_11910 : window 11910 5 := by decide +kernel
private theorem sub_11915 : window 11915 5 := by decide +kernel
private theorem sub_11920 : window 11920 5 := by decide +kernel
private theorem sub_11925 : window 11925 5 := by decide +kernel
private theorem sub_11930 : window 11930 5 := by decide +kernel
private theorem sub_11935 : window 11935 5 := by decide +kernel
private theorem sub_11940 : window 11940 5 := by decide +kernel
private theorem sub_11945 : window 11945 5 := by decide +kernel
private theorem sub_11950 : window 11950 5 := by decide +kernel
private theorem sub_11955 : window 11955 5 := by decide +kernel
private theorem sub_11960 : window 11960 5 := by decide +kernel
private theorem sub_11965 : window 11965 5 := by decide +kernel
private theorem sub_11970 : window 11970 5 := by decide +kernel
private theorem sub_11975 : window 11975 5 := by decide +kernel
private theorem sub_11980 : window 11980 5 := by decide +kernel
private theorem sub_11985 : window 11985 5 := by decide +kernel
private theorem sub_11990 : window 11990 5 := by decide +kernel
private theorem sub_11995 : window 11995 5 := by decide +kernel

theorem sweep_47 : window 11750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_11750 (window.add sub_11755 sub_11760))
    (window.add sub_11765 (window.add sub_11770 sub_11775)))
    (window.add (window.add sub_11780 (window.add sub_11785 sub_11790))
    (window.add sub_11795 (window.add sub_11800 sub_11805))))
    (window.add (window.add (window.add sub_11810 (window.add sub_11815 sub_11820))
    (window.add sub_11825 (window.add sub_11830 sub_11835)))
    (window.add (window.add sub_11840 (window.add sub_11845 sub_11850))
    (window.add (window.add sub_11855 sub_11860)
    (window.add sub_11865 sub_11870)))))
    (window.add (window.add (window.add (window.add sub_11875 (window.add sub_11880 sub_11885))
    (window.add sub_11890 (window.add sub_11895 sub_11900)))
    (window.add (window.add sub_11905 (window.add sub_11910 sub_11915))
    (window.add sub_11920 (window.add sub_11925 sub_11930))))
    (window.add (window.add (window.add sub_11935 (window.add sub_11940 sub_11945))
    (window.add sub_11950 (window.add sub_11955 sub_11960)))
    (window.add (window.add sub_11965 (window.add sub_11970 sub_11975))
    (window.add (window.add sub_11980 sub_11985)
    (window.add sub_11990 sub_11995))))))

end A211384AP19
#print axioms A211384AP19.sweep_47
