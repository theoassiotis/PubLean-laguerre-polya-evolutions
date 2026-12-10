module

public import GLNSpde.Finite.HuaPickrellAdapter
public import GLNSpde.Finite.ZeroTailReduction
public import HuaPickrell.SDE

/-! The stronger receiving Brownian family supplies a native Brownian basis.
The final adapter below keeps the continuous path realization explicit. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

/-- Our full-future Brownian convention supplies every native basis field,
without replacing the supplied filtration by a smaller natural one. -/
def huaPickrellBasisOfBrownianFamily {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration Time mΩ} {B : Fin n → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) : HuaPickrell.BrownianBasis n Ω P where
  filtration := F
  B := fun i t ω => B i ω t
  brownian := hB.2.2.1
  adapted := isBrownianFamily_stronglyAdapted hB
  independentPaths := hB.2.1.comp (fun _ p t => p t)
    (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  incrementIndependent := by
    intro s t hst
    apply indep_of_indep_of_le_left (hB.2.2.2.2 s)
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    have ht : s+(t-s) = t := add_tsub_cancel_of_le hst
    conv_lhs => rw [← ht]
    exact le_iSup_of_le i (le_iSup_of_le (t-s) le_rfl)
  coordinateIncrementIndependent := isBrownianFamily_increment_indep hB

def huaPickrellReversePath {n : ℕ} (p : Path (HuaPickrell.Chamber n)) : Path (W n) :=
  (⟨huaPickrellChamberToW, (huaPickrellChamberHomeomorph n).continuous⟩ :
    C(HuaPickrell.Chamber n, W n)).comp p

theorem continuous_huaPickrellReversePath {n : ℕ} :
    Continuous (huaPickrellReversePath (n := n)) := ContinuousMap.continuous_postcomp _

/-- Native instantaneous strictness justifies the drift bridge on every
finite integration interval, even when the initial row has ties. -/
theorem huaPickrell_drift_interval_ae {n : ℕ} (s : ℂ)
    (p : Path (HuaPickrell.Chamber n))
    (hp : ∀ t : Time, 0 < t → HuaPickrell.Strict (p t)) (i : Fin n) (T : Time) :
    (fun r : ℝ => hpFiniteDrift s (huaPickrellReversePath p r.toNNReal).1 i)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) (T : ℝ))]
        fun r => HuaPickrell.particleDrift s n i.rev (p r.toNNReal) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact huaPickrell_drift_eq s (p r.toNNReal) (hp _ (Real.toNNReal_pos.mpr hr.1)) i

/-- Every native drift integral agrees with the paper drift integral on
the reversed continuous row, through a possibly tied initial value. -/
theorem huaPickrell_drift_timeIntegral {n : ℕ} (s : ℂ)
    (p : Path (HuaPickrell.Chamber n))
    (hp : ∀ t : Time, 0 < t → HuaPickrell.Strict (p t)) (i : Fin n) (T : Time) :
    timeIntegral (fun t => hpFiniteDrift s (huaPickrellReversePath p t).1 i) T =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), HuaPickrell.particleDrift s n i.rev (p r.toNNReal) := by
  rw [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  exact integral_congr_ae (huaPickrell_drift_interval_ae s p hp i T)

/-- A native strong trajectory already bundled as measurable continuous
paths gives exactly the receiving weak Cauchy law (14). The stronger
receiving Brownian family is retained, including its whole-future field.
No existence theorem or dependency-pin upgrade is assumed by this adapter. -/
theorem huaPickrell_solvesSDE_of_path_realization
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) (B : Fin n → Ω → Path ℝ)
    (hB : isBrownianFamily (P : Measure Ω) F B) (s : ℂ) (x : HuaPickrell.Chamber n)
    (Y : Ω → Path (HuaPickrell.Chamber n)) (hY : Measurable Y)
    (hX : HuaPickrell.IsStrongHPPath s (huaPickrellBasisOfBrownianFamily hB) x
      (fun t ω => Y ω t)) :
    solvesSDE (P.map (fun ω => huaPickrellReversePath (Y ω)))
      (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i) := by
  let D := huaPickrellBasisOfBrownianFamily hB
  let Z := fun ω => huaPickrellReversePath (Y ω)
  have hTraj := hX.1.1
  have hZ : Measurable Z := continuous_huaPickrellReversePath.measurable.comp hY
  have hZa (t : Time) : Measurable[F t] (fun ω => Z ω t) :=
    (huaPickrellChamberHomeomorph n).continuous.measurable.comp (hTraj.adapted t).measurable
  have hZia (i : Fin n) (t : Time) : Measurable[F t] (fun ω => (Z ω t).1 i) :=
    ((continuous_apply i).comp continuous_subtype_val).measurable.comp (hZa t)
  refine ⟨Ω, mΩ, P, F, Z, (fun i => B i.rev), hZ, rfl, ?_, hZia,
    isBrownianFamily_precomp hB Fin.rev Fin.rev_injective, ?_, ?_⟩
  · intro t
    rw [← BorelSpace.measurable_eq (α := W n)]
    exact hZa t
  · filter_upwards [hTraj.driftIntegrable, hX.2.1] with ω hi hs i r
    have hInt (T : Time) : IntervalIntegrable
        (fun r : ℝ => hpFiniteDrift s (Z ω r.toNNReal).1 i) volume 0 (T : ℝ) := by
      apply (hi T i.rev).congr_ae
      rw [uIoc_of_le T.coe_nonneg]
      exact (huaPickrell_drift_interval_ae s (Y ω) hs i T).symm
    exact intervalIntegrable_timeExtension (g := fun t => hpFiniteDrift s (Z ω t).1 i) hInt 0 r
  · intro i T
    have hm := dyadicItoSum_tendstoInMeasure (D.brownian i.rev) D.filtration (D.adapted i.rev)
      (D.coordinateIncrementIndependent i.rev)
      (fun t ω => HuaPickrell.sigma ((Y ω t).1 i.rev))
      (hTraj.integrandAdapted i.rev) (hTraj.integrandContinuous i.rev) T
    apply hm.congr
    · intro k
      exact Eventually.of_forall fun ω => by
        change itoSum (fun t ω => HuaPickrell.sigma ((Y ω t).1 i.rev))
          (fun t ω => B i.rev ω t) T k ω =
            itoSum (fun t ω => hpFiniteDiffusion (Z ω t).1 i)
              (fun t ω => B i.rev ω t) T k ω
        simp only [itoSum, Z, huaPickrellReversePath, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, huaPickrell_sigma_eq]
    · filter_upwards [hTraj.equation, hTraj.initial, hX.2.1] with ω he hz hs
      have hT := he T i.rev
      have h0 := congrArg (fun q : HuaPickrell.Chamber n => q.1 i.rev) hz
      have hI := huaPickrell_drift_timeIntegral s (Y ω) hs i T
      change timeIntegral (fun t => hpFiniteDrift s (Z ω t).1 i) T = _ at hI
      change (Y ω T).1 i.rev = x.1 i.rev + _ + _ at hT
      rw [← h0, ← hI] at hT
      change _ = (Y ω T).1 i.rev - (Y ω 0).1 i.rev -
        timeIntegral (fun t => hpFiniteDrift s (Z ω t).1 i) T
      linarith only [hT]

/-- The same bridge before bundling paths: native instantaneous strictness
gives the paper drift integrability and literal dyadic equation on the
original Brownian probability space. -/
theorem huaPickrell_native_trajectory_dyadic
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (B : Fin n → Ω → Path ℝ)
    (hB : isBrownianFamily P F B) (s : ℂ) (x : HuaPickrell.Chamber n)
    (X : Time → Ω → HuaPickrell.Chamber n)
    (hX : HuaPickrell.IsStrongHPPath s (huaPickrellBasisOfBrownianFamily hB) x X) :
    (∀ᵐ ω ∂P, ∀ i (r : ℝ), IntervalIntegrable
      (fun u : ℝ => hpFiniteDrift s (huaPickrellChamberToW (X u.toNNReal ω)).1 i) volume 0 r) ∧
    (∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => hpFiniteDiffusion (huaPickrellChamberToW (X t ω)).1 i)
        (fun t ω => B i.rev ω t) T k) atTop
      (fun ω => (X T ω).1 i.rev-(X 0 ω).1 i.rev-
        timeIntegral (fun t => hpFiniteDrift s (huaPickrellChamberToW (X t ω)).1 i) T)) := by
  let D := huaPickrellBasisOfBrownianFamily hB
  have hTraj := hX.1.1
  have hEq : ∀ᵐ ω ∂P, ∀ i (T : Time),
      (fun u : ℝ => hpFiniteDrift s (huaPickrellChamberToW (X u.toNNReal ω)).1 i)
        =ᵐ[volume.restrict (Ioc (0 : ℝ) (T : ℝ))]
          fun u => HuaPickrell.particleDrift s n i.rev (X u.toNNReal ω) := by
    filter_upwards [hX.2.1] with ω hs i T
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact huaPickrell_drift_eq s _ (hs _ (Real.toNNReal_pos.mpr hu.1)) i
  constructor
  · filter_upwards [hTraj.driftIntegrable, hEq] with ω hi he i r
    have hInt (T : Time) : IntervalIntegrable
        (fun u : ℝ => hpFiniteDrift s (huaPickrellChamberToW (X u.toNNReal ω)).1 i) volume 0 (T : ℝ) := by
      apply (hi T i.rev).congr_ae
      rw [uIoc_of_le T.coe_nonneg]
      exact (he i T).symm
    exact intervalIntegrable_timeExtension
      (g := fun t => hpFiniteDrift s (huaPickrellChamberToW (X t ω)).1 i) hInt 0 r
  · intro i T
    have hm := dyadicItoSum_tendstoInMeasure (D.brownian i.rev) D.filtration (D.adapted i.rev)
      (D.coordinateIncrementIndependent i.rev)
      (fun t ω => HuaPickrell.sigma ((X t ω).1 i.rev))
      (hTraj.integrandAdapted i.rev) (hTraj.integrandContinuous i.rev) T
    apply hm.congr
    · intro k
      exact Eventually.of_forall fun ω => by
        change itoSum (fun t ω => HuaPickrell.sigma ((X t ω).1 i.rev))
          (fun t ω => B i.rev ω t) T k ω = _
        simp only [itoSum, huaPickrell_sigma_eq]
    · filter_upwards [hTraj.equation, hTraj.initial, hEq] with ω he hz hEqω
      have hT := he T i.rev
      have h0 := congrArg (fun q : HuaPickrell.Chamber n => q.1 i.rev) hz
      have hI : timeIntegral (fun t => hpFiniteDrift s (huaPickrellChamberToW (X t ω)).1 i) T =
          ∫ u in Ioc (0 : ℝ) (T : ℝ), HuaPickrell.particleDrift s n i.rev (X u.toNNReal ω) := by
        rw [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
        exact integral_congr_ae (hEqω i T)
      rw [← h0, ← hI] at hT
      linarith only [hT]

end GLNSpde
