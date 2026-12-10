module

public import HuaPickrell.BoundaryHP
import HuaPickrell.FiniteFeller
public import HuaPickrell.SpectralLinkFeller
public import OrbitalBeta.Foundations.OmegaChart
public import OrbitalBeta.Boundary.MainResults
public import OrbitalBeta.Foundations.CoherentCorrespondence
public import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

/-! Transfer of the orbital-beta boundary coordinates for the graph of spectra. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology ZeroAtInfty

namespace HuaPickrell.OrbitalBoundary

open OrbitalBeta
open OrbitalBeta.Draft
open OrbitalBeta.Foundations

/-- Both subspace charts use exactly the coordinates α⁺, α⁻, γ₁ and δ. -/
def deltaChartHomeomorph : DeltaBoundary ≃ₜ Boundary where
  toFun q := ⟨q.val, q.property.2.2.1, q.property.2.2.2.1, q.property.1, q.property.2.1,
    validDelta_plus_summable q.property, validDelta_minus_summable q.property,
    validDelta_tsum_le q.property⟩
  invFun w := ⟨w.val, w.property.2.2.1, w.property.2.2.2.1, w.property.1, w.property.2.1,
    fun m => (add_le_add
      (w.property.2.2.2.2.1.sum_le_tsum (Finset.range m) fun k _ => sq_nonneg (w.val.1 k))
      (w.property.2.2.2.2.2.1.sum_le_tsum (Finset.range m) fun k _ => sq_nonneg (w.val.2.1 k))).trans
        w.property.2.2.2.2.2.2⟩
  left_inv w := Subtype.ext (show w.val = w.val from rfl)
  right_inv w := Subtype.ext (show w.val = w.val from rfl)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The source boundary and the orbital-beta boundary have the same δ topology. -/
def boundaryHomeomorph : Omega ≃ₜ Boundary :=
  omegaDeltaHomeomorph.trans deltaChartHomeomorph

@[simp] theorem boundaryHomeomorph_deltaCoordinates (w : Omega) :
    (boundaryHomeomorph w).val = w.deltaCoordinates := rfl

theorem boundaryHomeomorph_gamma2 (w : Omega) :
    (boundaryHomeomorph w).gamma2 = w.gamma2 := by
  rw [Boundary.gamma2, boundaryHomeomorph_deltaCoordinates]
  simp only [Omega.deltaCoordinates, Omega.delta]
  ring

/-- Rank is preserved by reversing the order of a row. -/
def rowHomeomorph (n : ℕ) : Row n ≃ₜ Chamber n where
  toFun x := ⟨fun i => x.val i.rev, x.property.comp Fin.rev_anti⟩
  invFun y := ⟨fun i => y.val i.rev, y.property.comp_antitone Fin.rev_anti⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (Fin.rev_rev i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.val (Fin.rev_rev i))
  continuous_toFun := (continuous_pi fun i =>
    (continuous_apply (i.rev : Fin n)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (continuous_apply (i.rev : Fin n)).comp continuous_subtype_val).subtype_mk _

/-- The paper's `β = 2` corresponds to `θ = 1`. -/
def thetaOne : PositiveTheta := ⟨1, zero_lt_one⟩

theorem characteristic_thetaOne (w : Omega) (t : ℝ) :
    (boundaryHomeomorph w).characteristic t = characteristic w (.finite thetaOne) t := by
  rw [Boundary.characteristic, boundaryHomeomorph_gamma2, boundaryHomeomorph_deltaCoordinates]
  simp only [characteristic, Omega.deltaCoordinates, thetaOne, gammaFactor, Complex.ofReal_one,
    mul_one, div_one, Complex.cpow_one, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_neg, neg_mul, mul_neg, sub_neg_eq_add,
    neg_neg]

def betaBoundary : BoundaryInterface thetaOne := OrbitalBeta.boundaryInterface thetaOne

def nativeAdjacent : Links := OrbitalBeta.dixonAnderson (.finite thetaOne)

private theorem betaBoundary_links : betaBoundary.links = nativeAdjacent := by
  obtain ⟨L, hL, huniq⟩ := OrbitalBeta.existsUnique_dixonAnderson (.finite thetaOne)
  exact (huniq _ betaBoundary.links_spec).trans
    (huniq _ (OrbitalBeta.dixonAnderson_spec (.finite thetaOne))).symm

theorem nativePure_coherent (w : Omega) :
    OrbitalBeta.Draft.Coherent nativeAdjacent (betaBoundary.pure w) := by
  rw [← betaBoundary_links]
  exact (betaBoundary.classification.1 w).1

private theorem nativeMixture_coherent (μ : ProbabilityMeasure Omega) :
    OrbitalBeta.Draft.Coherent nativeAdjacent (betaBoundary.mix μ) := by
  rw [← betaBoundary_links]
  exact (betaBoundary.mixture.2.1 μ).1

/-- The native pure array law of the checked classification. -/
def nativePure : Kernel Omega Array :=
  OrbitalBeta.pureKernel betaBoundary.pure betaBoundary.mixture.1

private instance : IsMarkovKernel nativePure := by
  exact OrbitalBeta.pureKernel_isMarkov _ _

def nativeRowProjection (k : ℕ) : Kernel Array (Row (k + 1)) :=
  Kernel.deterministic (fun a : Array => a k) (measurable_pi_apply k)

private instance (k : ℕ) : IsMarkovKernel (nativeRowProjection k) := by
  unfold nativeRowProjection
  infer_instance

def nativeLink (k : ℕ) : Kernel Omega (Row (k + 1)) :=
  (nativeRowProjection k) ∘ₖ nativePure

private instance (k : ℕ) : IsMarkovKernel (nativeLink k) := by
  unfold nativeLink
  infer_instance

theorem nativeLink_apply (k : ℕ) (w : Omega) :
    nativeLink k w = (lawRowMarginals (betaBoundary.pure w) k : Measure (Row (k + 1))) := by
  change (nativeRowProjection k) ∘ₘ (betaBoundary.pure w : Measure Array) = _
  rw [nativeRowProjection, Measure.deterministic_comp_eq_map]
  rfl

private theorem nativeLink_coherent (k : ℕ) :
    (nativeAdjacent k) ∘ₖ (nativeLink (k + 1)) = nativeLink k := by
  ext w S hS
  change ((nativeAdjacent k) ∘ₘ (nativeLink (k + 1)) w) S = (nativeLink k) w S
  rw [nativeLink_apply, nativeLink_apply,
    ← coherent_backwardMarginals _ _ (nativePure_coherent w) k]

private theorem nativePure_comp_measure (μ : ProbabilityMeasure Omega) :
    nativePure ∘ₘ (μ : Measure Omega) = (betaBoundary.mix μ : Measure Array) := by
  ext S hS
  rw [Measure.bind_apply hS nativePure.aemeasurable, (betaBoundary.mixture.2.1 μ).2 S hS]
  rfl

private theorem nativeLink_comp_measure (k : ℕ) (μ : ProbabilityMeasure Omega) :
    (nativeLink k) ∘ₘ (μ : Measure Omega) =
      (lawRowMarginals (betaBoundary.mix μ) k : Measure (Row (k + 1))) := by
  rw [nativeLink, ← Measure.comp_assoc, nativePure_comp_measure, nativeRowProjection,
    Measure.deterministic_comp_eq_map]
  rfl

private theorem nativeLink_existsUnique (ν : RowMarginals) (hν : BackwardMarginals nativeAdjacent ν) :
    ∃! μ : ProbabilityMeasure Omega, ∀ k,
      (nativeLink k) ∘ₘ (μ : Measure Omega) = (ν k : Measure (Row (k + 1))) := by
  let M := orbitalBetaExtension (.finite thetaOne) ν
  have hM : OrbitalBeta.Draft.Coherent betaBoundary.links M := by
    rw [betaBoundary_links]
    exact orbitalBetaExtension_coherent (.finite thetaOne) ν hν
  obtain ⟨μ, hμ⟩ := betaBoundary.mixture.2.2.2 M hM
  have hmarg (k : ℕ) : Measure.map (fun a : Array => a k) (M : Measure Array) =
      (ν k : Measure (Row (k + 1))) :=
    orbitalBetaExtension_row (.finite thetaOne) ν hν k
  refine ⟨μ, ?_, ?_⟩
  · intro k
    rw [nativeLink_comp_measure, hμ]
    exact hmarg k
  · intro ρ hρ
    apply betaBoundary.mixture.2.2.1
    apply coherent_law_ext (.finite thetaOne)
      (betaBoundary.mix ρ) (betaBoundary.mix μ) (nativeMixture_coherent ρ) (nativeMixture_coherent μ)
    intro k
    change (lawRowMarginals (betaBoundary.mix ρ) k : Measure (Row (k + 1))) =
      (lawRowMarginals (betaBoundary.mix μ) k : Measure (Row (k + 1)))
    rw [← nativeLink_comp_measure, ← nativeLink_comp_measure, hρ, nativeLink_comp_measure, hμ]
    exact (hmarg k).symm

def pushKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) : Kernel X Y := Kernel.deterministic e e.measurable

private instance {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y) :
    IsMarkovKernel (pushKernel e) := by
  unfold pushKernel
  infer_instance

private theorem pushKernel_comp_symm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) : (pushKernel e) ∘ₖ (pushKernel e.symm) = Kernel.id := by
  unfold pushKernel
  rw [Kernel.deterministic_comp_deterministic]
  ext y S hS
  simp [Kernel.deterministic_apply, Kernel.id_apply]

def rowForward (n : ℕ) : Kernel (Row n) (Chamber n) :=
  pushKernel (rowHomeomorph n).toMeasurableEquiv

private instance (n : ℕ) : IsMarkovKernel (rowForward n) := by unfold rowForward; infer_instance

def rowBack (n : ℕ) : Kernel (Chamber n) (Row n) :=
  pushKernel (rowHomeomorph n).toMeasurableEquiv.symm

private theorem rowBack_comp_forward (n : ℕ) :
    (rowBack n) ∘ₖ (rowForward n) = Kernel.id :=
  pushKernel_comp_symm (rowHomeomorph n).toMeasurableEquiv.symm

private theorem rowForward_comp_back (n : ℕ) :
    (rowForward n) ∘ₖ (rowBack n) = Kernel.id :=
  pushKernel_comp_symm (rowHomeomorph n).toMeasurableEquiv

def parameterBack : Kernel Boundary Omega :=
  pushKernel boundaryHomeomorph.toMeasurableEquiv.symm

private instance : IsMarkovKernel parameterBack := by unfold parameterBack; infer_instance

/-- The orbital-beta adjacent links carried to the increasing chambers. -/
def orbitalAdjacent : AdjacentLinks := fun k =>
  (rowForward (k + 1)) ∘ₖ ((nativeAdjacent k) ∘ₖ (rowBack (k + 2)))

instance (k : ℕ) : IsMarkovKernel (orbitalAdjacent k) := by
  unfold orbitalAdjacent nativeAdjacent rowBack
  infer_instance

/-- A boundary-to-level link obtained from the same pure array family at every level. -/
def orbitalLink : BoundaryLinks := fun k =>
  (rowForward (k + 1)) ∘ₖ ((nativeLink k) ∘ₖ parameterBack)

instance (k : ℕ) : IsMarkovKernel (orbitalLink k) := by
  unfold orbitalLink
  infer_instance

/-- The transported pure links project consistently under the actual adjacent links. -/
theorem orbitalLink_coherent (k : ℕ) :
    (orbitalAdjacent k) ∘ₖ (orbitalLink (k + 1)) = orbitalLink k := by
  change (rowForward (k + 1) ∘ₖ (nativeAdjacent k ∘ₖ rowBack (k + 2))) ∘ₖ
      (rowForward (k + 2) ∘ₖ (nativeLink (k + 1) ∘ₖ parameterBack)) = _
  calc
    _ = rowForward (k + 1) ∘ₖ ((nativeAdjacent k ∘ₖ
        ((rowBack (k + 2) ∘ₖ rowForward (k + 2)) ∘ₖ nativeLink (k + 1))) ∘ₖ
          parameterBack) := by simp only [Kernel.comp_assoc]
    _ = orbitalLink k := by
      rw [rowBack_comp_forward, Kernel.id_comp, ← Kernel.comp_assoc, nativeLink_coherent,
        Kernel.comp_assoc]
      rfl

private def backLaws (ν : LevelLaws) : RowMarginals := fun k =>
  (ν k).map (rowHomeomorph (k + 1)).symm

private theorem orbCoherent_backLaws (ν : LevelLaws) (hν : HuaPickrell.Coherent orbitalAdjacent ν) :
    BackwardMarginals nativeAdjacent (backLaws ν) := by
  intro k
  have h (j : ℕ) :
      (backLaws ν j : Measure (Row (j + 1))) =
      (rowBack (j + 1)) ∘ₘ (ν j : Measure (Chamber (j + 1))) := by
    rw [rowBack, pushKernel, Measure.deterministic_comp_eq_map]
    rfl
  rw [h, h, ← hν k, Measure.comp_assoc, Measure.comp_assoc, orbitalAdjacent]
  have hc : rowBack (k + 1) ∘ₖ
      (rowForward (k + 1) ∘ₖ (nativeAdjacent k ∘ₖ rowBack (k + 2))) =
        nativeAdjacent k ∘ₖ rowBack (k + 2) := by
    rw [← Kernel.comp_assoc, rowBack_comp_forward, Kernel.id_comp]
  rw [hc]

private theorem orbitalLink_comp_eq (k : ℕ) (μ : ProbabilityMeasure Boundary) :
    (orbitalLink k) ∘ₘ (μ : Measure Boundary) =
      (rowForward (k + 1)) ∘ₘ
        ((nativeLink k) ∘ₘ ((μ.map boundaryHomeomorph.symm : ProbabilityMeasure Omega) :
          Measure Omega)) := by
  unfold orbitalLink
  rw [← Measure.comp_assoc, ← Measure.comp_assoc]
  congr 2
  unfold parameterBack pushKernel
  rw [Measure.deterministic_comp_eq_map]
  rfl

private theorem map_symm_map_boundary (μ : ProbabilityMeasure Omega) :
    (μ.map boundaryHomeomorph).map boundaryHomeomorph.symm = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map boundaryHomeomorph.symm.continuous.measurable
    boundaryHomeomorph.continuous.measurable]
  rw [show (boundaryHomeomorph.symm : Boundary → Omega) ∘ boundaryHomeomorph = id by
    funext w; exact boundaryHomeomorph.symm_apply_apply w, Measure.map_id]

/-- The checked β = 2 mixture and row correspondence give a bijective classification
of coherent families for the transported boundary links. -/
theorem orbitalLink_existsUnique (ν : LevelLaws) (hν : HuaPickrell.Coherent orbitalAdjacent ν) :
    ∃! μ : ProbabilityMeasure Boundary, ProjectsTo orbitalLink μ ν := by
  obtain ⟨μ, hμ, huniq⟩ := nativeLink_existsUnique (backLaws ν) (orbCoherent_backLaws ν hν)
  have h (k : ℕ) : (backLaws ν k : Measure (Row (k + 1))) =
      (rowBack (k + 1)) ∘ₘ (ν k : Measure (Chamber (k + 1))) := by
    rw [rowBack, pushKernel, Measure.deterministic_comp_eq_map]
    rfl
  refine ⟨μ.map boundaryHomeomorph, ?_, ?_⟩
  · intro k
    rw [orbitalLink_comp_eq, map_symm_map_boundary, hμ, h, Measure.comp_assoc,
      rowForward_comp_back, Measure.id_comp]
  · intro ρ hρ
    have hback : ρ.map boundaryHomeomorph.symm = μ := by
      apply huniq
      intro k
      rw [h]
      have hₖ := hρ k
      unfold ProjectsTo at hρ
      rw [orbitalLink_comp_eq] at hₖ
      rw [← hₖ, Measure.comp_assoc, rowBack_comp_forward, Measure.id_comp]
    have he := congrArg (fun ν : ProbabilityMeasure Omega =>
      ((ν.map boundaryHomeomorph : ProbabilityMeasure Boundary) : Measure Boundary)) hback
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map] at he ⊢
    rw [Measure.map_map boundaryHomeomorph.continuous.measurable
      boundaryHomeomorph.symm.continuous.measurable,
      show (boundaryHomeomorph : Omega → Boundary) ∘ boundaryHomeomorph.symm = id by
        funext w; exact boundaryHomeomorph.apply_symm_apply w, Measure.map_id] at he
    exact he

private def nativeRows (w : Omega) : RowMarginals := lawRowMarginals (betaBoundary.pure w)

private theorem nativePure_scalar (w : Omega) (k : ℕ) :
    Measure.map (fun a : Array => diagonal a k) (betaBoundary.pure w : Measure Array) =
      finiteDiagonalLaw thetaOne w :=
  (betaBoundary.classification.2.2.2.2 w).2.2 k

private theorem nativePure_diagonal (w : Omega) :
    diagonalLaw (betaBoundary.pure w) = iidDiagonalLaw thetaOne w := by
  have hi := (betaBoundary.classification.2.2.2.1 w).1
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_diagonal] at hi
  simpa only [diagonalLaw, iidDiagonalLaw, nativePure_scalar] using hi

private theorem bottomKernel_comp_nativeLink (n : ℕ) :
    (finiteBottomKernel (.finite thetaOne) n) ∘ₖ (nativeLink n) =
      (finiteBottomKernel (.finite thetaOne) 0) ∘ₖ (nativeLink 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finiteBottomKernel_succ, Kernel.comp_assoc]
    change _ ∘ₖ ((nativeAdjacent n) ∘ₖ nativeLink (n + 1)) = _
    rw [nativeLink_coherent, ih]

private theorem nativeRows_bottom (w : Omega) (n : ℕ) :
    dirichletTraceKernel thetaOne n ∘ₘ (nativeRows w n : Measure (Row (n + 1))) =
      finiteDiagonalLaw thetaOne w := by
  have h : dirichletTraceKernel thetaOne n = finiteBottomKernel (.finite thetaOne) n := by
    ext b S hS
    exact congrArg (fun ν : Measure ℝ => ν S) (finiteBottomKernel_dirichlet thetaOne n b).symm
  rw [h]
  change (finiteBottomKernel (.finite thetaOne) n) ∘ₘ
    (lawRowMarginals (betaBoundary.pure w) n : Measure _) = _
  rw [← nativeLink_apply, ← Kernel.comp_apply, bottomKernel_comp_nativeLink, nativeLink,
    ← Kernel.comp_assoc]
  have hzero : (finiteBottomKernel (.finite thetaOne) 0).comp (nativeRowProjection 0) =
      Kernel.deterministic (fun a : Array => diagonal a 0) (measurable_diagonal 0) := by
    rw [nativeRowProjection, Kernel.comp_deterministic_eq_comap]
    ext a S hS
    rw [Kernel.comap_apply, finiteBottomKernel_zero, Kernel.deterministic_apply]
    congr 2
    simp [diagonal, rowSum]
  rw [hzero, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ (measurable_diagonal 0)]
  exact nativePure_scalar w 0

def diagonalProduct (k : ℕ) (w : Omega) : ProbabilityMeasure (Fin (k + 1) → ℝ) :=
  (Measure.pi (fun _ : Fin (k + 1) => finiteDiagonalLaw thetaOne w)).toProbabilityMeasure

private theorem tendsto_diagonalProduct (k : ℕ) {u : ℕ → Omega} {w : Omega}
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun j => diagonalProduct k (u j)) atTop (𝓝 (diagonalProduct k w)) := by
  let ι := Fin (k + 1)
  let to₂ : (ι → ℝ) → PiLp 2 (fun _ : ι => ℝ) := WithLp.toLp 2
  let from₂ : PiLp 2 (fun _ : ι => ℝ) → (ι → ℝ) := WithLp.ofLp
  have hmap : Tendsto (fun j => (diagonalProduct k (u j)).map to₂) atTop
      (𝓝 ((diagonalProduct k w).map to₂)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    change Tendsto (fun j => charFun ((Measure.pi
      (fun _ : ι => finiteDiagonalLaw thetaOne (u j))).map (WithLp.toLp 2)) t) atTop
      (𝓝 (charFun ((Measure.pi (fun _ : ι => finiteDiagonalLaw thetaOne w)).map
        (WithLp.toLp 2)) t))
    simp_rw [charFun_pi, charFun_finiteDiagonalLaw]
    exact tendsto_finsetProd _ fun i _ =>
      ((continuous_characteristic_finite thetaOne (t i)).tendsto w).comp hu
  have hfrom : Continuous from₂ := PiLp.continuous_ofLp 2 _
  have hcomp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmap hfrom
  have hcancel (v : Omega) : ((diagonalProduct k v).map to₂).map from₂ = diagonalProduct k v := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hto : Continuous to₂ := PiLp.continuous_toLp 2 _
    rw [Measure.map_map hfrom.measurable hto.measurable]
    simp [from₂, to₂, Function.comp_def]
  simpa only [hcancel] using hcomp

theorem pure_prefix_diagonal (w : Omega) (k : ℕ) :
    prefixJointDiagonalLaw (betaBoundary.pure w) k = diagonalProduct k w := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [prefixJointDiagonalLaw_eq_map, ← map_initialCoordinates_diagonalLaw, nativePure_diagonal,
    map_initialCoordinates_iidDiagonalLaw]
  rfl

private theorem nativeRows_tight {u : ℕ → Omega} {w : Omega} (hu : Tendsto u atTop (𝓝 w)) (k : ℕ) :
    IsTightMeasureSet (Set.range (fun j => (nativeRows (u j) k : Measure (Row (k + 1))))) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun j => (finiteDiagonalLaw thetaOne (u j)).toProbabilityMeasure
  have hμ : Tendsto μ atTop (𝓝 (finiteDiagonalLaw thetaOne w).toProbabilityMeasure) :=
    ((continuous_finiteDiagonalLaw thetaOne).tendsto w).comp hu
  have ht := isTightMeasureSet_range_of_probabilityMeasure_tendsto hμ
  refine isTightMeasureSet_rows_of_dirichletTrace_mixtures thetaOne k
    (fun j => (nativeRows (u j) k : Measure (Row (k + 1)))) (ht.subset ?_)
  rintro ρ ⟨j, rfl⟩
  exact ⟨j, (Measure.coe_toProbabilityMeasure _).trans (nativeRows_bottom (u j) k).symm⟩

private theorem nativeRows_continuous (k : ℕ) : Continuous (fun w : Omega => nativeRows w k) := by
  apply SeqContinuous.continuous
  intro u w hu
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have huₙ : Tendsto (u ∘ ns) atTop (𝓝 w) := hu.comp hns
  obtain ⟨ν, φ, hφ, hlimit⟩ :=
    exists_rowMarginals_subsequence (fun i => nativeRows (u (ns i)))
      (nativeRows_tight huₙ)
  have hcoh : BackwardMarginals nativeAdjacent ν := by
    intro j
    exact dixonAnderson_comp_eq_of_tendsto (.finite thetaOne) j (hlimit (j + 1)) (hlimit j)
      (Eventually.of_forall fun i =>
        coherent_backwardMarginals nativeAdjacent _ (nativePure_coherent (u (ns (φ i)))) j)
  let M := orbitalBetaExtension (.finite thetaOne) ν
  have hM := orbitalBetaExtension_coherent (.finite thetaOne) ν hcoh
  have hMr : lawRowMarginals M = ν := lawRowMarginals_orbitalBetaExtension (.finite thetaOne) ν hcoh
  have hPrefix (j : ℕ) :
      Tendsto (fun i => arrayPrefixLaw (betaBoundary.pure (u (ns (φ i)))) j) atTop
        (𝓝 (arrayPrefixLaw M j)) := by
    rw [arrayPrefixLaw_eq_orbitalBetaPrefixMeasure (.finite thetaOne) M hM j, hMr]
    have hp (v : Omega) := arrayPrefixLaw_eq_orbitalBetaPrefixMeasure (.finite thetaOne)
      (betaBoundary.pure v) (nativePure_coherent v) j
    simp_rw [hp]
    exact tendsto_orbitalBetaPrefixMeasure_probabilityMeasure (.finite thetaOne) j (hlimit j)
  have hdiag : diagonalLaw M = iidDiagonalLaw thetaOne w := by
    apply measure_eq_of_initialCoordinates
    intro j
    rw [map_initialCoordinates_diagonalLaw, map_initialCoordinates_iidDiagonalLaw,
      ← prefixJointDiagonalLaw_eq_map]
    have hprob : prefixJointDiagonalLaw M j = diagonalProduct j w := by
      apply tendsto_nhds_unique
        (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
          (hPrefix j) (continuous_prefixDiagonalVector j))
      change Tendsto (fun i => prefixJointDiagonalLaw (betaBoundary.pure (u (ns (φ i)))) j)
        atTop (𝓝 (diagonalProduct j w))
      simp only [pure_prefix_diagonal]
      exact tendsto_diagonalProduct j (huₙ.comp hφ.tendsto_atTop)
    exact congrArg (fun ρ : ProbabilityMeasure (Fin (j + 1) → ℝ) =>
      (ρ : Measure (Fin (j + 1) → ℝ))) hprob
  have hMeq := OrbitalBeta.coherentIIDDiagonalUnique thetaOne w M (betaBoundary.pure w)
    hM (nativePure_coherent w) hdiag (nativePure_diagonal w)
  have hν : ν = nativeRows w := hMr.symm.trans (congrArg lawRowMarginals hMeq)
  refine ⟨φ, ?_⟩
  simpa only [hν, Function.comp_apply] using hlimit k

theorem orbitalLink_weaklyContinuous (k : ℕ) :
    Continuous (fun w : Boundary => (orbitalLink k w).toProbabilityMeasure) := by
  have h : (fun w : Boundary => (orbitalLink k w).toProbabilityMeasure) =
      fun w => (nativeRows (boundaryHomeomorph.symm w) k).map (rowHomeomorph (k + 1)) := by
    funext w
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map]
    unfold orbitalLink rowForward parameterBack pushKernel
    rw [Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_eq_map,
      Kernel.map_apply _ (rowHomeomorph (k + 1)).toMeasurableEquiv.measurable, Kernel.comap_apply,
      nativeLink_apply]
    rfl
  rw [h]
  exact (ProbabilityMeasure.continuous_map (rowHomeomorph (k + 1)).continuous).comp
    ((nativeRows_continuous k).comp boundaryHomeomorph.symm.continuous)


/-- A single scalar compact-return estimate suffices at every boundary level. -/
def ScalarBoundaryEscape : Prop :=
  ∀ R : ℝ, Tendsto (fun w : Boundary => (finiteDiagonalLaw thetaOne
    (boundaryHomeomorph.symm w)).real (Set.Icc (-R) R)) (cocompact Boundary) (𝓝 0)

private theorem orbitalLink_apply (k : ℕ) (w : Boundary) :
    orbitalLink k w =
      (nativeRows (boundaryHomeomorph.symm w) k : Measure (Row (k + 1))).map
        (rowHomeomorph (k + 1)) := by
  unfold orbitalLink rowForward parameterBack pushKernel
  rw [Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_eq_map,
      Kernel.map_apply _ (rowHomeomorph (k + 1)).toMeasurableEquiv.measurable,
      Kernel.comap_apply, nativeLink_apply]
  rfl

lemma orbitalLink_mass_le_scalar (k : ℕ) (K : Set (Chamber (k + 1))) (hK : IsCompact K) :
    ∃ R : ℝ, ∀ w : Boundary,
      (orbitalLink k w).real K ≤
        (finiteDiagonalLaw thetaOne (boundaryHomeomorph.symm w)).real (Set.Icc (-R) R) := by
  let f₁ : Chamber (k + 1) → ℝ := fun x => x.val 0
  let f₂ : Chamber (k + 1) → ℝ := fun x => x.val (Fin.last k)
  have cf₁ : Continuous f₁ := (continuous_apply _).comp continuous_subtype_val
  have cf₂ : Continuous f₂ := (continuous_apply _).comp continuous_subtype_val
  obtain ⟨R₁, h₁⟩ := (hK.image cf₁).isBounded.exists_norm_le
  obtain ⟨R₂, h₂⟩ := (hK.image cf₂).isBounded.exists_norm_le
  let R := max R₁ R₂
  refine ⟨R, fun w => ?_⟩
  let ρ : ProbabilityMeasure (Row (k + 1)) := nativeRows (boundaryHomeomorph.symm w) k
  let B := finiteBottomKernel (.finite thetaOne) k
  let T := (rowHomeomorph (k + 1)) ⁻¹' K
  have hT : MeasurableSet T := (rowHomeomorph (k + 1)).continuous.measurable hK.measurableSet
  have hB : B ∘ₘ (ρ : Measure (Row (k + 1))) =
      finiteDiagonalLaw thetaOne (boundaryHomeomorph.symm w) := by
    have heq : B = dirichletTraceKernel thetaOne k := by
      ext b S hS
      exact congrArg (fun ν : Measure ℝ => ν S) (finiteBottomKernel_dirichlet thetaOne k b)
    rw [heq]
    exact nativeRows_bottom _ _
  have hbound (b : Row (k + 1)) (hb : b ∈ T) : B b (Set.Icc (-R) R) = 1 := by
    let x := rowHomeomorph (k + 1) b
    have hx : x ∈ K := hb
    have e₁ : |x.val 0| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (h₁ (f₁ x) ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have e₂ : |x.val (Fin.last k)| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (h₂ (f₂ x) ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    apply (mem_ae_iff_prob_eq_one measurableSet_Icc).1
    filter_upwards [finiteBottomKernel_ae_mem_Icc (.finite thetaOne) k b] with y hy
    have hx₁ : x.val 0 = b.val (Fin.last k) := by
      change b.val (Fin.rev 0) = _
      rw [Fin.rev_zero]
    have hx₂ : x.val (Fin.last k) = b.val 0 := by
      change b.val (Fin.rev (Fin.last k)) = _
      rw [Fin.rev_last]
    exact ⟨((abs_le.mp e₁).1.trans (hx₁.trans_le hy.1)),
      hy.2.trans (hx₂.symm.trans_le (abs_le.mp e₂).2)⟩
  have hmass : (orbitalLink k w) K ≤
      (finiteDiagonalLaw thetaOne (boundaryHomeomorph.symm w)) (Set.Icc (-R) R) := by
    rw [orbitalLink_apply, Measure.map_apply (rowHomeomorph (k + 1)).continuous.measurable
      hK.measurableSet, ← hB, Measure.bind_apply measurableSet_Icc (Kernel.aemeasurable _)]
    change (ρ : Measure _) T ≤ ∫⁻ b, B b (Set.Icc (-R) R) ∂(ρ : Measure _)
    rw [← lintegral_indicator_one hT]
    apply lintegral_mono
    intro b
    by_cases hb : b ∈ T
    · simp [hb, hbound b hb]
    · simp [hb]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hmass

theorem orbitalLink_mapsC0 (h : ScalarBoundaryEscape) (k : ℕ) : MapsC0 (orbitalLink k) := by
  apply mapsC0_of_continuity_and_compact_escape
  · intro g
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g.toBCF).comp
      (orbitalLink_weaklyContinuous k)
  · intro K hK
    obtain ⟨R, hR⟩ := orbitalLink_mass_le_scalar k K hK
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h R)
      (fun _ => measureReal_nonneg) hR

/-- Identify the spectrum of the paper's finite Hermitian Fourier law with the
transported pure orbital row. The statement uses the actual Fourier law,
with no assertion about the existence of a Hermitian model. -/
def BoundaryFourierIdentification : Prop :=
  ∀ (k : ℕ) (w : Boundary) (μ : ProbabilityMeasure (Hermitian (k + 1))),
    IsBoundaryMatrixLaw w μ → (μ : Measure (Hermitian (k + 1))).map orderedSpectrum = orbitalLink k w

theorem eq_orbitalLink_of_fourier (h : BoundaryFourierIdentification)
    {links : BoundaryLinks} (hlinks : ∀ k, IsBoundaryLink (links k)) :
    links = orbitalLink := by
  funext k
  ext w E hE
  obtain ⟨μ, hμ, heq⟩ := (hlinks k).2 w
  exact congrArg (fun ν : Measure (Chamber (k + 1)) => ν E) (heq.trans (h k w μ hμ))



theorem orbitalAdjacent_eq_spectralLink (k : ℕ) :
    orbitalAdjacent k = SpectralLink.kernel k := by
  ext x S hS
  rw [SpectralLink.kernel_apply]
  unfold orbitalAdjacent rowForward rowBack pushKernel
  rw [Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_eq_map,
      Kernel.map_apply _ (rowHomeomorph (k + 1)).toMeasurableEquiv.measurable,
      Kernel.comap_apply]
  rfl

theorem orbitalAdjacent_isSpectralLink (k : ℕ) : IsSpectralLink (orbitalAdjacent k) := by
  rw [orbitalAdjacent_eq_spectralLink]
  exact SpectralLink.isSpectralLink k

/-- The remaining model-specific inputs are the two compact-return statements
and the Hermitian Fourier identification. -/
theorem boundaryClassificationInput_of_orbital
    (hKC0 : ∀ k, MapsC0 (orbitalAdjacent k))
    (hescape : ScalarBoundaryEscape) (hFourier : BoundaryFourierIdentification) :
    BoundaryClassificationInput := by
  intro links hlinks
  rw [eq_orbitalLink_of_fourier hFourier hlinks]
  exact ⟨orbitalAdjacent, orbitalAdjacent_isSpectralLink,
    fun k => ⟨inferInstance, hKC0 k⟩,
    fun k => ⟨inferInstance, orbitalLink_mapsC0 hescape k⟩,
    orbitalLink_coherent, orbitalLink_existsUnique⟩


/-- The bottom scalar law of the transported pure array. -/
def boundaryScalarLaw (w : Boundary) : ProbabilityMeasure ℝ :=
  (finiteDiagonalLaw thetaOne (boundaryHomeomorph.symm w)).toProbabilityMeasure

private theorem boundaryScalarData (w : Boundary) :
    (boundaryHomeomorph.symm w).gamma1 = w.val.2.2.1 ∧
      (boundaryHomeomorph.symm w).delta = w.val.2.2.2 := by
  have h := boundaryHomeomorph_deltaCoordinates (boundaryHomeomorph.symm w)
  rw [boundaryHomeomorph.apply_symm_apply] at h
  exact ⟨(congrArg (fun x : BoundaryCoordinates => x.2.2.1) h).symm,
    (congrArg (fun x : BoundaryCoordinates => x.2.2.2) h).symm⟩

theorem boundaryScalarLaw_mean (w : Boundary) :
    (∫ x : ℝ, x ∂(boundaryScalarLaw w : Measure ℝ)) = w.val.2.2.1 := by
  exact (integral_id_finiteDiagonalLaw thetaOne (boundaryHomeomorph.symm w)).trans
    (boundaryScalarData w).1

theorem boundaryScalarLaw_variance (w : Boundary) :
    variance id (boundaryScalarLaw w : Measure ℝ) = w.val.2.2.2 := by
  rw [boundaryScalarLaw, Measure.coe_toProbabilityMeasure, variance_id_finiteDiagonalLaw]
  simpa only [thetaOne, div_one] using (boundaryScalarData w).2

theorem boundaryScalarLaw_centeredSecondMoment (w : Boundary) :
    Integrable (fun x : ℝ => (x - w.val.2.2.1)^2) (boundaryScalarLaw w : Measure ℝ) ∧
      (∫ x : ℝ, (x - w.val.2.2.1)^2 ∂(boundaryScalarLaw w : Measure ℝ)) = w.val.2.2.2 := by
  have hL : MemLp (id : ℝ → ℝ) 2 (boundaryScalarLaw w : Measure ℝ) :=
    memLp_two_id_finiteDiagonalLaw thetaOne (boundaryHomeomorph.symm w)
  refine ⟨?_, ?_⟩
  · have h := hL.sub (memLp_const (w.val.2.2.1) : MemLp
        (fun _ : ℝ => w.val.2.2.1) 2 (boundaryScalarLaw w : Measure ℝ))
    exact h.integrable_sq
  · have hv := boundaryScalarLaw_variance w
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa only [id_eq, boundaryScalarLaw_mean] using hv

private theorem gammaFactor_one_norm_sq (u t : ℝ) :
    ‖gammaFactor u 1 t‖ ^ 2 = (1 + u ^ 2 * t ^ 2)⁻¹ := by
  unfold gammaFactor
  simp only [Complex.ofReal_one, div_one, Complex.cpow_one, norm_div, div_pow]
  have hpoly : ‖1 - Complex.I * (u : ℂ) * (t : ℂ)‖ ^ 2 = 1 + u ^ 2 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hw : ‖Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [hpoly, hw, one_pow, one_div]

private theorem one_add_sum_le_prod (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (n : ℕ) :
    1 + ∑ k ∈ Finset.range n, b k ≤ ∏ k ∈ Finset.range n, (1 + b k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum : 0 ≤ ∑ k ∈ Finset.range n, b k := Finset.sum_nonneg fun k _ => hb k
    calc
      _ ≤ (1 + ∑ k ∈ Finset.range n, b k) * (1 + b n) := by
        nlinarith [mul_nonneg hsum (hb n)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one (hb n))

private theorem gammaProduct_norm_sq_le (a : ℕ → ℝ) (ha : Summable (fun k => (a k)^2))
    (t : ℝ) :
    ‖∏' k, gammaFactor (a k) 1 t‖ ^ 2 * (1 + (∑' k, (a k)^2) * t ^ 2) ≤ 1 := by
  let b : ℕ → ℝ := fun k => a k ^ 2 * t ^ 2
  have hb (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hsum := (ha.mul_right (t ^ 2)).hasSum.tendsto_sum_nat
  have hprod := (multipliable_gammaFactor ha 1 t one_ne_zero).hasProd.tendsto_prod_nat
  have hfinite (n : ℕ) :
      ‖∏ k ∈ Finset.range n, gammaFactor (a k) 1 t‖ ^ 2 *
        (1 + ∑ k ∈ Finset.range n, b k) ≤ 1 := by
    rw [Complex.norm_prod, ← Finset.prod_pow]
    simp_rw [gammaFactor_one_norm_sq]
    change (∏ k ∈ Finset.range n, (1 + b k)⁻¹) * (1 + ∑ k ∈ Finset.range n, b k) ≤ 1
    rw [Finset.prod_inv_distrib]
    have hp : 0 < ∏ k ∈ Finset.range n, (1 + b k) :=
      Finset.prod_pos (fun k _ => by linarith [hb k])
    calc
      _ ≤ (∏ k ∈ Finset.range n, (1 + b k))⁻¹ * (∏ k ∈ Finset.range n, (1 + b k)) :=
        mul_le_mul_of_nonneg_left (one_add_sum_le_prod b hb n) (by positivity)
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have ht := (hprod.norm.pow 2).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add hsum)
  have hl := le_of_tendsto ht (Eventually.of_forall hfinite)
  rwa [tsum_mul_right] at hl

private theorem gaussianFactor_norm_sq_le (g x t : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ) - (g : ℂ) * (t : ℂ) ^ 2 / 2)‖ ^ 2 *
      (1 + g * t ^ 2) ≤ 1 := by
  rw [Complex.norm_exp]
  have hr : (Complex.I * (x : ℂ) * (t : ℂ) - (g : ℂ) * (t : ℂ) ^ 2 / 2).re =
      -g * t ^ 2 / 2 := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [hr, pow_two, ← Real.exp_add, show -g * t ^ 2 / 2 + -g * t ^ 2 / 2 = -(g * t ^ 2) by ring,
    Real.exp_neg]
  calc
    _ ≤ (Real.exp (g * t ^ 2))⁻¹ * Real.exp (g * t ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (g * t ^ 2)])
        (by positivity)
    _ = 1 := inv_mul_cancel₀ (Real.exp_ne_zero _)

private theorem characteristic_norm_sq (w : Omega) (t : ℝ) :
    ‖characteristic w (.finite thetaOne) t‖ ^ 2 * (1 + w.delta * t ^ 2) ≤ 1 := by
  let A := w.gamma2 * t ^ 2
  let B := (∑' k, (w.alphaPlus k)^2) * t ^ 2
  let C := (∑' k, (w.alphaMinus k)^2) * t ^ 2
  have hA : 0 ≤ A := mul_nonneg w.gamma2_nonneg (sq_nonneg t)
  have hB : 0 ≤ B := mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg t)
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg t)
  have hsum : 1 + w.delta * t ^ 2 ≤ (1 + A) * (1 + B) * (1 + C) := by
    change 1 + (w.gamma2 + _ + _) * t ^ 2 ≤ _
    have h₁ : 1 + A + B ≤ (1 + A) * (1 + B) := by nlinarith [mul_nonneg hA hB]
    have h₂ : 1 + (A + B) + C ≤ (1 + (A + B)) * (1 + C) := by
      nlinarith [mul_nonneg (add_nonneg hA hB) hC]
    calc
      _ = 1 + (A + B) + C := by dsimp [A, B, C]; ring
      _ ≤ (1 + (A + B)) * (1 + C) := h₂
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let G := Complex.exp (Complex.I * (w.gamma1 : ℂ) * (t : ℂ) - (w.gamma2 : ℂ) * (t : ℂ)^2 / 2)
  let P := ∏' k, gammaFactor (w.alphaPlus k) 1 t
  let Q := ∏' k, gammaFactor (-w.alphaMinus k) 1 t
  have hG : ‖G‖ ^ 2 * (1 + A) ≤ 1 := gaussianFactor_norm_sq_le w.gamma2 w.gamma1 t
  have hP : ‖P‖ ^ 2 * (1 + B) ≤ 1 := gammaProduct_norm_sq_le w.alphaPlus w.plus_sq_summable t
  have hQ : ‖Q‖ ^ 2 * (1 + C) ≤ 1 := by
    simpa only [Q, C, neg_sq] using gammaProduct_norm_sq_le (fun k => -w.alphaMinus k)
      (by simpa only [neg_sq] using w.minus_sq_summable) t
  have heq : characteristic w (.finite thetaOne) t = G * P * Q := by
    simp [G, P, Q, characteristic, thetaOne]
  rw [heq, Complex.norm_mul, Complex.norm_mul, mul_pow, mul_pow]
  calc
    _ ≤ ‖G‖ ^ 2 * ‖P‖ ^ 2 * ‖Q‖ ^ 2 * ((1 + A) * (1 + B) * (1 + C)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (‖G‖ ^ 2 * (1 + A)) * (‖P‖ ^ 2 * (1 + B)) * (‖Q‖ ^ 2 * (1 + C)) := by ring
    _ ≤ 1 := by
      have hGP := mul_le_mul hG hP (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
      have hGPQ := mul_le_mul hGP hQ (by positivity) (by norm_num : (0 : ℝ) ≤ 1 * 1)
      simpa only [one_mul] using hGPQ

theorem boundaryScalarLaw_charFun_sq (w : Boundary) (t : ℝ) :
    ‖charFun (boundaryScalarLaw w : Measure ℝ) t‖ ^ 2 * (1 + w.val.2.2.2 * t ^ 2) ≤ 1 := by
  rw [boundaryScalarLaw, Measure.coe_toProbabilityMeasure, charFun_finiteDiagonalLaw,
    ← (boundaryScalarData w).2]
  exact characteristic_norm_sq (boundaryHomeomorph.symm w) t







section HermitianFourier

open scoped ComplexConjugate Matrix.Norms.Elementwise

private theorem complexDual_eq_trace {n : ℕ} (L : StrongDual ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, ∀ H, L H = (T * H).trace := by
  let T : Matrix (Fin n) (Fin n) ℂ := fun i j => L (Matrix.single j i 1)
  refine ⟨T, fun H => ?_⟩
  have hH : H = ∑ i, ∑ j, H i j • Matrix.single i j (1 : ℂ) := by
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single H
  calc
    L H = L (∑ i, ∑ j, H i j • Matrix.single i j (1 : ℂ)) := congrArg L hH
    _ = ∑ i, ∑ j, H i j * L (Matrix.single i j 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = (T * H).trace := by
      simp only [Matrix.trace, Matrix.diag, T]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

private def hermitianPart {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Hermitian n :=
  ⟨(2 : ℂ)⁻¹ • (T + star T), by
    change star ((2 : ℂ)⁻¹ • (T + star T)) = _
    rw [star_smul, star_add, star_star]
    norm_num
    rw [add_comm]⟩

private theorem real_trace_hermitianPart {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (H : Hermitian n) :
    (((hermitianPart T).val * H.val).trace).re = ((T * H.val).trace).re := by
  have hs : (star T * H.val).trace = star ((T * H.val).trace) := by
    calc
      _ = (H.val * star T).trace := Matrix.trace_mul_comm _ _
      _ = (star (T * H.val)).trace := by rw [star_mul, H.property.star_eq]
      _ = star ((T * H.val).trace) := Matrix.trace_conjTranspose _
  change (((2 : ℂ)⁻¹ • (T + star T)) * H.val).trace.re = _
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
  change ((2 : ℂ)⁻¹ * ((T * H.val).trace + (star T * H.val).trace)).re = _
  rw [hs]
  simp [Complex.mul_re]
  ring

private theorem realDual_eq_hermitianTrace {n : ℕ} (L : StrongDual ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ∃ T : Hermitian n, ∀ H : Hermitian n, L H.val = (Matrix.trace (T.val * H.val)).re := by
  let L' : StrongDual ℂ (Matrix (Fin n) (Fin n) ℂ) := L.extendRCLike
  obtain ⟨T, hT⟩ := complexDual_eq_trace L'
  refine ⟨hermitianPart T, fun H => ?_⟩
  rw [real_trace_hermitianPart, ← hT]
  exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L H.val).symm

/-- The Hermitian Fourier identity specifies at most one finite probability law. -/
theorem boundaryMatrixLaw_unique {n : ℕ} {w : Boundary}
    {μ ν : ProbabilityMeasure (Hermitian n)} (hμ : IsBoundaryMatrixLaw w μ)
    (hν : IsBoundaryMatrixLaw w ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  let entries : Hermitian n → Fin n → Fin n → ℂ := fun H i j => H.val i j
  have hm : Measurable entries := Measurable.of_eval fun i =>
    Measurable.of_eval fun j => by
      change Measurable (fun H : Hermitian n => H.val i j)
      exact ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_subtype_val : Continuous (Subtype.val : Hermitian n →
          Matrix (Fin n) (Fin n) ℂ)))).measurable
  have hclosed : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.IsHermitian} := by
    change IsClosed {A : Matrix (Fin n) (Fin n) ℂ | star A = A}
    exact isClosed_eq continuous_star continuous_id
  have hemb : MeasurableEmbedding entries := by
    exact @Topology.IsClosedEmbedding.measurableEmbedding
      (Hermitian n) (Matrix (Fin n) (Fin n) ℂ) _
      (HuaPickrell.instMeasurableSpaceHermitian n) (HuaPickrell.instBorelSpaceHermitian n)
      _ _ _ (Subtype.val : Hermitian n → Matrix (Fin n) (Fin n) ℂ)
      hclosed.isClosedEmbedding_subtypeVal
  apply hemb.map_injective
  apply Measure.ext_of_charFunDual (E := Fin n → Fin n → ℂ)
  funext L
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hm.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)]
  let L' : StrongDual ℝ (Matrix (Fin n) (Fin n) ℂ) := { L.toLinearMap with cont := L.cont }
  obtain ⟨T, hT⟩ := realDual_eq_hermitianTrace L'
  have hfun : (fun H : Hermitian n => Complex.exp ((L (entries H) : ℂ) * Complex.I)) =
      fun H => Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ)) := by
    funext H
    change Complex.exp ((L' H.val : ℂ) * Complex.I) = _
    rw [hT H, mul_comm]
  rw [hfun, hμ T, hν T]

/-- A realised Hermitian model for the pure orbital row discharges the
Fourier identification by uniqueness of the stated Fourier law. -/
theorem boundaryFourierIdentification_of_realisation
    (h : ∀ (k : ℕ) (w : Boundary), ∃ μ : ProbabilityMeasure (Hermitian (k + 1)),
      IsBoundaryMatrixLaw w μ ∧
        (μ : Measure (Hermitian (k + 1))).map orderedSpectrum = orbitalLink k w) :
    BoundaryFourierIdentification := by
  intro k w μ hμ
  obtain ⟨ν, hν, hrow⟩ := h k w
  rw [boundaryMatrixLaw_unique hμ hν]
  exact hrow

end HermitianFourier

end HuaPickrell.OrbitalBoundary
