module

public import InterlacingDiffusions.Analysis.ScalarCDFContinuity
public import InterlacingDiffusions.Analysis.DiffusionBlockBoundary
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Derivatives of actual full scalar cumulative laws from an interior density.
Only the restriction of the full law to the open interior has a density;
endpoint atoms remain in the cumulative laws and cancel in local differences. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Interval

namespace InterlacingDiffusions

/-- The interior density converts actual full-law mass of an interior set to
its Lebesgue integral. No condition is imposed on the law outside the interior. -/
theorem measureReal_eq_integral_of_interior_density
    (μ : Measure ℝ) (I : Set ℝ) (f : ℝ → ℝ)
    (hdensity : μ.restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (f x)))
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ I)
    (hfm : AEStronglyMeasurable f (volume.restrict A)) (hf : ∀ x ∈ A, 0 ≤ f x) :
    μ.real A = ∫ x in A, f x := by
  have he : μ A = ∫⁻ x in A, ENNReal.ofReal (f x) := by
    calc
      μ A = (μ.restrict I) A := by rw [Measure.restrict_apply hA,inter_eq_left.mpr hAI]
      _ = ∫⁻ x in A, ENNReal.ofReal (f x) := by
        rw [hdensity,withDensity_apply _ hA,Measure.restrict_restrict hA,inter_eq_left.mpr hAI]
  rw [measureReal_def,he]
  symm
  apply integral_eq_lintegral_of_nonneg_ae _ hfm
  filter_upwards [ae_restrict_mem hA] with x hx
  exact hf x hx

/-- Exact right-inclusive tail increment, with both thresholds and the full
intervening interval in the density interior. -/
theorem measureReal_Ici_sub_Ici_of_interior_density
    (μ : Measure ℝ) [IsFiniteMeasure μ] (I : Set ℝ) (f : ℝ → ℝ)
    (hdensity : μ.restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : ContinuousOn f I) (hfn : ∀ x ∈ I, 0 ≤ f x)
    {a b : ℝ} (hab : a ≤ b) (hseg : Icc a b ⊆ I) :
    μ.real (Ici a) - μ.real (Ici b) = ∫ x in a..b, f x := by
  have hmass : μ.real (Ico a b) = ∫ x in Ico a b, f x :=
    measureReal_eq_integral_of_interior_density μ I f hdensity measurableSet_Ico
      (Ico_subset_Icc_self.trans hseg)
      (((hf.mono hseg).integrableOn_Icc).mono_set Ico_subset_Icc_self).aestronglyMeasurable
      (fun x hx => hfn x (hseg (Ico_subset_Icc_self hx)))
  have hμ := measureReal_sdiff (μ := μ) (Ici_subset_Ici.mpr hab) measurableSet_Ici
  rw [Ici_sdiff_Ici,hmass] at hμ
  rw [← hμ,intervalIntegral.integral_of_le hab,integral_Ico_eq_integral_Ioc]

/-- Genuine threshold derivative of the actual full right-inclusive tail.
Endpoint atoms are allowed, since only local interior increments enter FTC. -/
theorem hasDerivAt_measureReal_Ici_of_interior_density
    (μ : Measure ℝ) [IsFiniteMeasure μ] (I : Set ℝ) (hI : IsOpen I) (f : ℝ → ℝ)
    (hdensity : μ.restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : ContinuousOn f I) (hfn : ∀ x ∈ I, 0 ≤ f x) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun r => μ.real (Ici r)) (-f x) x := by
  have hd := (hasDerivAt_const x (μ.real (Ici x))).sub
    (intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := f) (a := x))
      (hf.stronglyMeasurableAtFilter hI x hx) (hf.continuousAt (hI.mem_nhds hx)))
  simp only [zero_sub] at hd
  apply hd.congr_of_eventuallyEq
  obtain ⟨a,b,hxab,hnb,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds hx)
  filter_upwards [hnb] with y hy
  change μ.real (Ici y) = μ.real (Ici x) - ∫ r in x..y, f r
  have hxy : uIcc x y ⊆ I := (uIcc_subset_Icc hxab hy).trans hsub
  rcases le_total x y with hle | hle
  · have hh := measureReal_Ici_sub_Ici_of_interior_density μ I f hdensity hf hfn hle
      (by simpa only [uIcc_of_le hle] using hxy)
    linarith only [hh]
  · have hh := measureReal_Ici_sub_Ici_of_interior_density μ I f hdensity hf hfn hle
      (by simpa only [uIcc_of_ge hle] using hxy)
    have hi : (∫ r in x..y, f r) = -(∫ r in y..x, f r) := intervalIntegral.integral_symm y x
    rw [hi]
    linarith only [hh]

/-- The full law has no atom at any interior density point; physical endpoint
atoms are unrestricted. This feeds actual CDF time-continuity statements. -/
theorem measure_singleton_eq_zero_of_interior_density
    (μ : Measure ℝ) (I : Set ℝ) (f : ℝ → ℝ)
    (hdensity : μ.restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (f x)))
    {x : ℝ} (hx : x ∈ I) : μ {x} = 0 := by
  have he : μ {x} = (μ.restrict I) {x} := by
    rw [Measure.restrict_apply (measurableSet_singleton x),inter_eq_left.mpr (singleton_subset_iff.mpr hx)]
  rw [he,hdensity,withDensity_apply _ (measurableSet_singleton x)]
  simp

/-- Equality to the actual full dual tail on a neighborhood transfers the
threshold derivative. Equality only at the observed point would not suffice. -/
theorem hasDerivAt_of_eqOn_full_tail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (I : Set ℝ) (hI : IsOpen I) (f G : ℝ → ℝ)
    (hdensity : μ.restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : ContinuousOn f I) (hfn : ∀ x ∈ I, 0 ≤ f x)
    (heq : EqOn G (fun r => μ.real (Ici r)) I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt G (-f x) x := by
  apply (hasDerivAt_measureReal_Ici_of_interior_density μ I hI f hdensity hf hfn hx).congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds hx] with r hr
  exact heq hr

/-- Actual interior Siegmund cumulative duality differentiates the primal
full cumulative probability in its starting point. Endpoint atoms are retained
on both sides of the supplied actual probability identity. -/
theorem hasDerivAt_primalCDF_of_siegmund
    (P : ℝ → Measure ℝ) (Phat : Measure ℝ) [IsFiniteMeasure Phat]
    (I : Set ℝ) (hI : IsOpen I) (phat : ℝ → ℝ) (y : ℝ)
    (hdensity : Phat.restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (phat x)))
    (hphat : ContinuousOn phat I) (hphatn : ∀ x ∈ I, 0 ≤ phat x)
    (hduality : ∀ r ∈ I, P r (Iic y) = Phat (Ici r)) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun r => (P r).real (Iic y)) (-phat x) x := by
  apply hasDerivAt_of_eqOn_full_tail Phat I hI phat _ hdensity hphat hphatn _ hx
  intro r hr
  exact congrArg ENNReal.toReal (hduality r hr)

/-- The same derivative for a named actual primal cumulative function. -/
theorem hasDerivAt_cumulative_of_full_dual_density
    (F phat : ℝ → ℝ → ℝ) (Phat : ℝ → Measure ℝ) (y : ℝ) [IsFiniteMeasure (Phat y)]
    (I : Set ℝ) (hI : IsOpen I)
    (hdensity : (Phat y).restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (phat y x)))
    (hphat : ContinuousOn (phat y) I) (hphatn : ∀ x ∈ I, 0 ≤ phat y x)
    (hduality : ∀ r ∈ I, F r y = (Phat y).real (Ici r)) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun r => F r y) (-phat y x) x :=
  hasDerivAt_of_eqOn_full_tail (Phat y) I hI (phat y) _ hdensity hphat hphatn hduality hx

/-- The literal source D entry, with its reverse/source speed ratio, follows
from differentiated actual cumulative duality and the named dual speed symmetry. -/
theorem BlockFormula.DCDF_eq_of_full_dual_density
    (F phat : ℝ → ℝ → ℝ) (Phat : ℝ → Measure ℝ) (mhat : ℝ → ℝ)
    (y z : ℝ) [IsFiniteMeasure (Phat z)] (I : Set ℝ) (hI : IsOpen I) (hy : y ∈ I)
    (hdensity : (Phat z).restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (phat z x)))
    (hphat : ContinuousOn (phat z) I) (hphatn : ∀ x ∈ I, 0 ≤ phat z x)
    (hduality : ∀ r ∈ I, F r z = (Phat z).real (Ici r))
    (hm : mhat y ≠ 0) (hsym : phat z y * mhat z = phat y z * mhat y) :
    BlockFormula.DCDF F mhat y z = phat y z :=
  BlockFormula.DCDF_eq F phat mhat y z hm
    (hasDerivAt_cumulative_of_full_dual_density F phat Phat z I hI hdensity hphat hphatn hduality hy).deriv hsym

/-- Unfolded ratio form of the same actual D entry identity. -/
theorem neg_speedRatio_deriv_cumulative_of_full_dual_density
    (F phat : ℝ → ℝ → ℝ) (Phat : ℝ → Measure ℝ) (mhat : ℝ → ℝ)
    (y z : ℝ) [IsFiniteMeasure (Phat z)] (I : Set ℝ) (hI : IsOpen I) (hy : y ∈ I)
    (hdensity : (Phat z).restrict I = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (phat z x)))
    (hphat : ContinuousOn (phat z) I) (hphatn : ∀ x ∈ I, 0 ≤ phat z x)
    (hduality : ∀ r ∈ I, F r z = (Phat z).real (Ici r))
    (hm : mhat y ≠ 0) (hsym : phat z y * mhat z = phat y z * mhat y) :
    -(mhat z / mhat y) * deriv (fun r => F r z) y = phat y z :=
  BlockFormula.DCDF_eq_of_full_dual_density F phat Phat mhat y z I hI hy hdensity hphat hphatn hduality hm hsym

end InterlacingDiffusions
