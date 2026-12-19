import PrismExamples.Proofs.WlanTable

/-! # wlan: the kernel's check of the abstract states, part 4 of 4

For `Proofs/Wlan.lean`: the table's rows 15 to 19 (`rows15` .. `rows19`), in slices of 100,
each its own kernel check (`decide +kernel`). The check is split over 4 files so that no one Lean process
holds the kernel's work for all of them. -/

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

theorem slice15_0 : ((rows15.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice15_1 : ((rows15.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice15_2 : ((rows15.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice15_3 : ((rows15.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk15 : rows15.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice15_0 (all_drop_step 100 100 slice15_1
    (all_drop_step 200 100 slice15_2 (all_drop_step 300 100 slice15_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice16_0 : ((rows16.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice16_1 : ((rows16.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice16_2 : ((rows16.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice16_3 : ((rows16.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk16 : rows16.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice16_0 (all_drop_step 100 100 slice16_1
    (all_drop_step 200 100 slice16_2 (all_drop_step 300 100 slice16_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice17_0 : ((rows17.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice17_1 : ((rows17.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice17_2 : ((rows17.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice17_3 : ((rows17.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk17 : rows17.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice17_0 (all_drop_step 100 100 slice17_1
    (all_drop_step 200 100 slice17_2 (all_drop_step 300 100 slice17_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice18_0 : ((rows18.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice18_1 : ((rows18.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice18_2 : ((rows18.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice18_3 : ((rows18.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk18 : rows18.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice18_0 (all_drop_step 100 100 slice18_1
    (all_drop_step 200 100 slice18_2 (all_drop_step 300 100 slice18_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice19_0 : ((rows19.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice19_1 : ((rows19.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice19_2 : ((rows19.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice19_3 : ((rows19.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk19 : rows19.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice19_0 (all_drop_step 100 100 slice19_1
    (all_drop_step 200 100 slice19_2 (all_drop_step 300 100 slice19_3 (all_drop_end 400 (by decide +kernel))))))

end PrismExamples.Proofs.Wlan
