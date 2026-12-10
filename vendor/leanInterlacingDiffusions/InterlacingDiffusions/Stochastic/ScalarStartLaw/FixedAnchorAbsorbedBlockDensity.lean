module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedBlockPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedTerminalDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSourceRankEquivalences

/-! Actual absorbed CDF rectangle positivity and terminal differentiation
reduce the strict-chamber source block sign to continuous killed densities
and the local backward and dual identities. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- The source block is nonnegative on a strict chamber for the actual
absorbed CDF, given its continuous killed density, local backward
differentiability, and cumulative dual derivative with speed symmetry. -/
theorem absorbedBlockDensity_nonneg_of_killed_density
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) (t : ℝ≥0)
    (p phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hStart : StrictMono (Sum.elim x y ∘ r))
    (hTerminal : StrictMono (Sum.elim xp yp ∘ r))
    (hDensity : ∀ z : I, F.kernel R (z,t) = volume.withDensity (fun w => ENNReal.ofReal (p z.val w)))
    (hContinuous : ∀ z ∈ I, ContinuousOn (p z) I)
    (hNonneg : ∀ z ∈ I, ∀ w ∈ I, 0 ≤ p z w)
    (hBack : ∀ i j, DifferentiableAt ℝ (fun z => p z (xp j)) (y i))
    (hDual : ∀ i j, HasDerivAt (fun z => F.absorbedRealCDF t z (yp j))
      (-phat (yp j) (y i)) (y i))
    (hSym : ∀ i j, phat (yp j) (y i) * mhat (yp j) = phat (y i) (yp j) * mhat (y i))
    (hMy : ∀ i, 0 < mhat (y i)) (hMyp : ∀ i, 0 < mhat (yp i)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun k => (r.symm k).val) (.inl i) (.inr j))
      p (F.absorbedRealCDF t) phat mhat x xp y yp := by
  have hDeriv {z w : ℝ} (hz : z ∈ I) (hw : w ∈ I) :
      HasDerivAt (F.absorbedRealCDF t z) (p z w) w :=
    F.hasDerivAt_absorbedRealCDF_terminal R hnull ⟨z,hz⟩ t (p z)
      (hDensity ⟨z,hz⟩) (hContinuous z hz) (hNonneg z hz) hw
  have hD (i j : Fin ny) :
      BlockFormula.DCDF (F.absorbedRealCDF t) mhat (y i) (yp j) = phat (y i) (yp j) :=
    BlockFormula.DCDF_eq (F.absorbedRealCDF t) phat mhat (y i) (yp j) (hMy i).ne'
      (hDual i j).deriv (hSym i j)
  apply F.absorbedBlockDensity_nonneg_of_local_rows R hc hnull r t p phat mhat x xp y yp
    hx hxp hy hyp hStart hTerminal hMy hMyp hD
    (fun i j => hDeriv (hx i) (hxp j)) (fun i j => hDeriv (hy i) (hxp j))
    _ hBack (fun i j => (hDual i j).differentiableAt)
  have hNear (i : Fin ny) : ∀ᶠ k : ℝ in 𝓝[>] 0, y i + k ∈ I := by
    have hC : Continuous (fun k : ℝ => y i + k) := continuous_const.add continuous_id
    have hlim : Tendsto (fun k : ℝ => y i + k) (𝓝[>] 0) (𝓝 (y i)) := by
      simpa only [add_zero] using
        (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (R.isOpen.mem_nhds (hy i))
  exact (eventually_all.mpr hNear).mono fun _ hk i j => hDeriv (hk i) (hxp j)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
