import ISDE.Approximation.RankOneSpline
import ISDE.Intertwiners.PositiveChart
import ISDE.StateApprox
import Mathlib.MeasureTheory.Measure.Portmanteau
import OrbitalBeta.Boundary.MainResults

/-! The finite corner links and the boundary links at the pinned
Dixon–Anderson parameter one. This file constructs the links on the
full row spaces and proves that positive starts give positive rows. -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

/-- The constructed boundary interface at `θ = β/2 = 1`. -/
noncomputable def unitaryOrbitalBoundary : BoundaryInterface thetaOne := boundaryInterface thetaOne

/-- The finite orbital projection from rank `N + 1` to rank `k + 1`. -/
noncomputable def finiteDACorner (k N : ℕ) (hk : k ≤ N) :
    Kernel (Row (N + 1)) (Row (k + 1)) :=
  finiteOrbitalRowKernel (dixonAnderson (.finite thetaOne)) k N hk

instance finiteDACorner_isMarkov (k N : ℕ) (hk : k ≤ N) :
    IsMarkovKernel (finiteDACorner k N hk) := by
  unfold finiteDACorner
  infer_instance

/-- The pure row law from the constructed probability boundary. -/
noncomputable def boundaryDACorner (k : ℕ) : Kernel Omega (Row (k + 1)) :=
  (pureKernel unitaryOrbitalBoundary.pure unitaryOrbitalBoundary.mixture.1).map (fun a => a k)

instance boundaryDACorner_isMarkov (k : ℕ) : IsMarkovKernel (boundaryDACorner k) := by
  unfold boundaryDACorner
  letI := pureKernel_isMarkov unitaryOrbitalBoundary.pure unitaryOrbitalBoundary.mixture.1
  exact Kernel.IsMarkovKernel.map _ (measurable_pi_apply k)

theorem boundaryDACorner_apply (k : ℕ) (ω : Omega) :
    boundaryDACorner k ω =
      (unitaryOrbitalBoundary.pure ω : Measure Array).map (fun a => a k) :=
  Kernel.map_apply
    (pureKernel unitaryOrbitalBoundary.pure unitaryOrbitalBoundary.mixture.1) (measurable_pi_apply k) ω

theorem boundaryDACorner_consistent (k : ℕ) :
    dixonAnderson (.finite thetaOne) k ∘ₖ boundaryDACorner (k + 1) = boundaryDACorner k := by
  ext ω S hS
  rw [Kernel.comp_apply, boundaryDACorner_apply, boundaryDACorner_apply]
  have hc := (unitaryOrbitalBoundary.classification.1 ω).1.2 k Set.univ
    (MeasurableSet.univ) S hS
  change (unitaryOrbitalBoundary.pure ω : Measure Array) (univ ∩ {a | a k ∈ S}) =
    ∫⁻ a in univ, dixonAnderson (.finite thetaOne) k (a (k+1)) S
      ∂(unitaryOrbitalBoundary.pure ω : Measure Array) at hc
  change Measure.bind
    ((unitaryOrbitalBoundary.pure ω : Measure Array).map (fun a => a (k + 1)))
      (dixonAnderson (.finite thetaOne) k) S = _
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe (dixonAnderson (.finite thetaOne) k) hS)
      (measurable_pi_apply (k + 1)), Measure.map_apply (measurable_pi_apply k) hS]
  rw [univ_inter, Measure.restrict_univ] at hc
  exact hc.symm

/-- The nonnegative part of an orbital row space is closed. -/
def nonnegativeOrbitalRows (N : ℕ) : Set (Row N) := {b | ∀ i, 0 ≤ b.val i}

theorem isClosed_nonnegativeOrbitalRows (N : ℕ) :
    IsClosed (nonnegativeOrbitalRows N) := by
  have he : nonnegativeOrbitalRows N = ⋂ i : Fin N, {b : Row N | 0 ≤ b.val i} := by
    ext b
    simp [nonnegativeOrbitalRows]
  rw [he]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const ((continuous_apply i).comp continuous_subtype_val)

private theorem dixonAnderson_ae_nonnegative (n : ℕ) (b : Row (n + 2))
    (hb : b ∈ nonnegativeOrbitalRows (n + 2)) :
    ∀ᵐ a ∂dixonAnderson (.finite thetaOne) n b, a ∈ nonnegativeOrbitalRows (n + 1) := by
  filter_upwards [((dixonAnderson_spec (.finite thetaOne)).2 n b).1] with a ha
  intro i
  exact (hb i.succ).trans (ha i).1

theorem finiteDACorner_ae_nonnegative (k N : ℕ) (hk : k ≤ N) (b : Row (N + 1))
    (hb : b ∈ nonnegativeOrbitalRows (N + 1)) :
    ∀ᵐ a ∂finiteDACorner k N hk b, a ∈ nonnegativeOrbitalRows (k + 1) := by
  induction N with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rw [finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.id_apply]
    exact (ae_dirac_iff ((isClosed_nonnegativeOrbitalRows 1).measurableSet)).mpr hb
  | succ N ih =>
    by_cases h : k = N + 1
    · subst k
      rw [finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.id_apply]
      exact (ae_dirac_iff ((isClosed_nonnegativeOrbitalRows _).measurableSet)).mpr hb
    have hk' : k ≤ N := by omega
    rw [finiteDACorner, finiteOrbitalRowKernel_succ_top _ _ _ hk', Kernel.comp_apply]
    apply Measure.ae_comp_of_ae_ae (isClosed_nonnegativeOrbitalRows _).measurableSet
    filter_upwards [dixonAnderson_ae_nonnegative N b hb] with a ha
    exact ih hk' a ha

/-- The finite projections converge weakly whenever the exact orbital
finite embeddings converge in the O–V coordinates. -/
theorem tendsto_finiteDACorner_of_ovLimit {a : Array} {ω : Omega}
    (h : OVLimit a ω) (k : ℕ) :
    Tendsto (fun n => (finiteDACorner k (k + n) (Nat.le_add_right k n) (a (k + n))).toProbabilityMeasure)
      atTop (𝓝 (boundaryDACorner k ω).toProbabilityMeasure) := by
  have ht := orbitalPrefixLaw_tendsto_of_iidDiagonalInputs thetaOne
    (orbitalJointDiagonalLimit_of_pairFourier thetaOne (orbitalPairFourierLimit thetaOne))
    (coherentIIDDiagonalUnique thetaOne) a ω h k
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
    (f := fun p : OrbitalPrefix (k+1) => p.2) continuous_snd
  have hμ : ((arrayPrefixLaw (unitaryOrbitalBoundary.pure ω) k).map Prod.snd :
      ProbabilityMeasure (Row (k + 1))) = (boundaryDACorner k ω).toProbabilityMeasure := by
    apply Subtype.ext
    change Measure.map Prod.snd
      ((unitaryOrbitalBoundary.pure ω : Measure Array).map (arrayPrefix k)) = boundaryDACorner k ω
    rw [boundaryDACorner_apply, Measure.map_map measurable_snd (measurable_arrayPrefix k)]
    rfl
  change Tendsto (fun n => (orbitalPrefixLaw (.finite thetaOne) k n a).map Prod.snd)
    atTop (𝓝 ((arrayPrefixLaw (unitaryOrbitalBoundary.pure ω) k).map Prod.snd)) at hs
  rw [hμ] at hs
  refine hs.congr fun n => ?_
  apply Subtype.ext
  change Measure.map Prod.snd
    (finiteOrbitalProjection (dixonAnderson (.finite thetaOne)) k (k + n)
      (Nat.le_add_right k n) (a (k + n))) =
    finiteDACorner k (k + n) (Nat.le_add_right k n) (a (k + n))
  rw [finiteDACorner, finiteOrbitalRowKernel, Kernel.map_apply _ measurable_snd]

/-- The finite approximation written in the unscaled link coordinates. -/
noncomputable def approximateUnscaled (ω : OmegaPlus) (n : ℕ) : WFin (n + 1) :=
  ⟨fun i => (n + 1 : ℝ) * (approximateScaled ω n).val i,
    fun _ _ hij => mul_le_mul_of_nonneg_left ((approximateScaled ω n).property.1 hij) (by positivity),
    fun i => mul_nonneg (by positivity) ((approximateScaled ω n).property.2 i)⟩

@[simp] theorem scaleFiniteRow_approximateUnscaled (ω : OmegaPlus) (n : ℕ) :
    scaleFiniteRow (approximateUnscaled ω n) = approximateScaled ω n := by
  apply Subtype.ext
  funext i
  change (n + 1 : ℝ) * (approximateScaled ω n).val i / ((↑(n + 1) : ℝ)) =
    (approximateScaled ω n).val i
  rw [Nat.cast_add, Nat.cast_one, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem OVLimit_of_tendsto_rowBoundary {a : Array} {ω : Omega}
    (h : Tendsto (rowBoundary a) atTop (𝓝 ω)) : OVLimit a ω := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine ((continuous_alphaPlus_eval i).tendsto ω |>.comp h).congr fun n => ?_
    exact congrArg (fun q : DeltaSpace => q.1 i) (rowBoundary_coordinates a n)
  · intro i
    refine ((continuous_alphaMinus_eval i).tendsto ω |>.comp h).congr fun n => ?_
    exact congrArg (fun q : DeltaSpace => q.2.1 i) (rowBoundary_coordinates a n)
  · refine (continuous_gamma1.tendsto ω |>.comp h).congr fun n => ?_
    exact congrArg (fun q : DeltaSpace => q.2.2.1) (rowBoundary_coordinates a n)
  · refine (continuous_delta.tendsto ω |>.comp h).congr fun n => ?_
    exact congrArg (fun q : DeltaSpace => q.2.2.2) (rowBoundary_coordinates a n)

/-- Positive boundary parameters yield positive row laws. This uses the
checked orbital approximation and closed nonnegative chambers. -/
theorem boundaryDACorner_ae_nonnegative (k : ℕ) (ω : OmegaPlus) :
    ∀ᵐ b ∂boundaryDACorner k (orbitalPositive ω), b ∈ nonnegativeOrbitalRows (k + 1) := by
  let a : Array := fun n => orbitalRow (approximateUnscaled ω n)
  have hr (n : ℕ) :
      rowBoundary a n = orbitalPositive (embedScaled (approximateScaled ω n)) := by
    rw [← orbitalPositive_embedUnscaled_eq_rowBoundary a n (approximateUnscaled ω n) rfl,
      embedUnscaled, scaleFiniteRow_approximateUnscaled]
  have ht : Tendsto (rowBoundary a) atTop (𝓝 (orbitalPositive ω)) :=
    ((continuous_orbitalPositive.tendsto ω).comp (tendsto_embedScaled_approximateScaled ω)).congr
      (fun n => (hr n).symm)
  have hl := tendsto_finiteDACorner_of_ovLimit (OVLimit_of_tendsto_rowBoundary ht) k
  let S := nonnegativeOrbitalRows (k + 1)
  have hS : IsClosed S := isClosed_nonnegativeOrbitalRows _
  have hzero (n : ℕ) : finiteDACorner k (k + n) (Nat.le_add_right k n) (a (k + n)) Sᶜ = 0 := by
    exact ae_iff.mp (finiteDACorner_ae_nonnegative k (k + n) (Nat.le_add_right k n)
      (a (k + n)) (approximateUnscaled ω _).property.2)
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hS.isOpen_compl
  apply ae_iff.mpr
  change boundaryDACorner k (orbitalPositive ω) Sᶜ = 0
  simpa only [Measure.coe_toProbabilityMeasure, hzero, liminf_const, nonpos_iff_eq_zero] using hlim

/-- A nonnegative array with an O–V limit necessarily lies in the positive
chart, including the zero Gaussian variance condition. -/
theorem mem_range_orbitalPositive_of_nonnegative_ovLimit {a : Array} {ω : Omega}
    (ha : ∀ n, a n ∈ nonnegativeOrbitalRows (n + 1)) (hω : OVLimit a ω) :
    ω ∈ range orbitalPositive := by
  apply isProperMap_orbitalPositive.isClosed_range.mem_of_tendsto
    (tendsto_rowBoundary_of_ovLimit hω)
  exact Eventually.of_forall fun n =>
    ⟨embedUnscaled (⟨(a n).val, (a n).property, ha n⟩ : WFin (n + 1)),
      orbitalPositive_embedUnscaled_eq_rowBoundary a n _ rfl⟩

private def arrayWithRow (N : ℕ) (b : Row (N + 1)) : Array :=
  fun j => if h : N = j then h ▸ b else ⟨0, fun _ _ _ => le_rfl⟩

@[simp] private theorem arrayWithRow_apply_self (N : ℕ) (b : Row (N + 1)) :
    arrayWithRow N b N = b := by simp [arrayWithRow]

/-- The unscaled finite embedding (40) into the full orbital boundary. -/
noncomputable def embedOrbitalRow (N : ℕ) (b : Row (N + 1)) : Omega :=
  rowBoundary (arrayWithRow N b) N

theorem rowBoundary_eq_embedOrbitalRow (a : Array) (n : ℕ) :
    rowBoundary a n = embedOrbitalRow n (a n) := by
  apply deltaCoordinates_injective
  rw [embedOrbitalRow, rowBoundary_coordinates, rowBoundary_coordinates]
  have hplus : alphaPlusAt a n = alphaPlusAt (arrayWithRow n (a n)) n := by
    funext k
    unfold alphaPlusAt
    rw [arrayWithRow_apply_self]
  have hminus : alphaMinusAt a n = alphaMinusAt (arrayWithRow n (a n)) n := by
    funext k
    unfold alphaMinusAt
    rw [arrayWithRow_apply_self]
  simp only [statisticCoordinates, gamma1At, deltaAt, arrayWithRow_apply_self, ← hplus, ← hminus]

theorem embedOrbitalRow_of_positive (N : ℕ) (b : WFin (N + 1)) :
    embedOrbitalRow N (orbitalRow b) = orbitalPositive (embedUnscaled b) :=
  (orbitalPositive_embedUnscaled_eq_rowBoundary _ N b (arrayWithRow_apply_self N _)).symm

theorem finiteDiagonalLaw_embedOrbitalRow (N : ℕ) (b : Row (N + 1)) :
    finiteDiagonalLaw thetaOne (embedOrbitalRow N b) = rankOneEmbeddedBoundary b.val := by
  rw [embedOrbitalRow, ← rankOneEmbeddedBoundary_eq_finiteDiagonalLaw, arrayWithRow_apply_self]

theorem boundaryDACorner_bottom (ω : Omega) :
    (boundaryDACorner 0 ω).map (fun b => b.val 0) = finiteDiagonalLaw thetaOne ω := by
  have hm : Measurable (fun b : Row 1 => b.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [boundaryDACorner_apply, Measure.map_map hm (measurable_pi_apply 0)]
  have h := (pureBoundaryDiagonal thetaOne ω).2.2 0
  have he : (fun a : Array => OrbitalBeta.Draft.diagonal a 0) =
      (fun a : Array => (a 0).val 0) := by
    funext a
    change (∑ j : Fin 1, (a 0).val j) = _
    exact Fin.sum_univ_one _
  rw [he] at h
  exact h

theorem finiteDACorner_bottom (N : ℕ) (b : Row (N + 1)) :
    (finiteDACorner 0 N (Nat.zero_le N) b).map (fun a => a.val 0) = rankOneSpline b.val := by
  have hm : Measurable (fun a : Row 1 => a.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [← Kernel.map_apply _ hm, ← finiteBottomKernel_one_eq_rankOneSpline N b]
  congr 1
  clear b
  induction N with
  | zero =>
    ext x s hs
    rw [finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.map_apply _ hm,
      Kernel.id_apply, Measure.map_dirac' hm, finiteBottomKernel_zero]
  | succ N ih =>
    rw [finiteDACorner, finiteOrbitalRowKernel_succ_top _ _ _ (Nat.zero_le N),
      Kernel.map_comp, finiteBottomKernel_succ]
    exact congrArg (fun K => K ∘ₖ dixonAnderson (.finite thetaOne) N) ih

end ISDE
