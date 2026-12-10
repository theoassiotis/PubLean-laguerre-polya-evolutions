module

public import HuaPickrell.PathComparison
public import HuaPickrell.Prerequisites
import LaguerreEvolution.Internal.LocalItoLocality
import Mathlib.Tactic

/-! Equivalence with the additive singular equation in Lamperti coordinates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace HuaPickrell

universe u

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure IsAdditiveHPSolutionFrom (s : ℂ) (D : BrownianBasis n Ω μ) (y : Ω → Chamber n)
    (Y : Time → Ω → Chamber n) : Prop where
  initial : Y 0 =ᵐ[μ] y
  adapted : StronglyAdapted D.filtration Y
  continuous : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω)
  driftIntegrable : ∀ᵐ ω ∂μ, ∀ (t : Time) i, IntervalIntegrable
    (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal ω)) volume 0 (t : ℝ)
  equation : ∀ᵐ ω ∂μ, ∀ (t : Time) i,
    (Y t ω).val i = (y ω).val i + Real.sqrt 2 * (D.B i t ω - D.B i 0 ω) +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (Y r.toNNReal ω)
  strict : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (Y r.toNNReal ω)

abbrev IsAdditiveHPSolution (s : ℂ) (D : BrownianBasis n Ω μ) (y : Chamber n)
    (Y : Time → Ω → Chamber n) : Prop := IsAdditiveHPSolutionFrom s D (fun _ => y) Y

theorem isAdditiveHPSolution_arsinh (D : BrownianBasis n Ω μ)
    {s : ℂ} {x : Chamber n} {X : Time → Ω → Chamber n} (hX : IsHPSolution s D x X) :
    IsAdditiveHPSolution s D (arsinhChamber x) (fun t ω => arsinhChamber (X t ω)) := by
  have h := arsinh_equation_of_isHPSolution D hX
  exact ⟨hX.1.initial.mono fun _ hω => congrArg arsinhChamber hω,
    fun t => (continuous_arsinhChamber n).comp_stronglyMeasurable (hX.1.adapted t),
    hX.1.continuous.mono fun _ hω => (continuous_arsinhChamber n).comp hω,
    h.mono fun _ hω t i => (hω t i).1,
    h.mono fun _ hω t i => (hω t i).2,
    hX.2.mono fun _ hω => hω.mono fun _ hr => Real.arsinh_strictMono.comp hr⟩

private theorem intervalIntegrable_of_nonneg_endpoints {g : ℝ≥0 → ℝ}
    (h : ∀ t : Time, IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume 0 (t : ℝ)) :
    ∀ t : ℝ, IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume 0 t := by
  intro t
  rcases le_total 0 t with ht | ht
  · simpa only [Real.coe_toNNReal t ht] using h t.toNNReal
  · apply (intervalIntegrable_const (c := g 0)).congr_uIoo
    intro r hr
    rw [uIoo_of_ge ht] at hr
    simp only [Real.toNNReal_of_nonpos hr.2.le]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse coordinate change solves the actual unbounded-coefficient local Itô equation. -/
theorem isHPSolution_sinh (D : BrownianBasis n Ω μ)
    {s : ℂ} {y : Chamber n} {Y : Time → Ω → Chamber n} (hY : IsAdditiveHPSolution s D y Y) :
    IsHPSolution s D (sinhChamber y) (fun t ω => sinhChamber (Y t ω)) := by
  classical
  let X := fun t ω => sinhChamber (Y t ω)
  let U := fun (i : Fin n) t ω => (Y t ω).val i
  let b := fun (i : Fin n) t ω => additiveParticleDrift s i (Y t ω)
  let K : Time → Ω → ℝ := fun _ _ => Real.sqrt 2
  have hKAdapt : StronglyAdapted D.filtration K := fun _ => stronglyMeasurable_const
  have hKCont : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω) := Eventually.of_forall fun _ => continuous_const
  have hU (i : Fin n) : Continuous (fun z : Chamber n => z.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hUa (i : Fin n) : StronglyAdapted D.filtration (U i) :=
    fun t => (hU i).comp_stronglyMeasurable (hY.adapted t)
  have hUc (i : Fin n) : ∀ᵐ ω ∂μ, Continuous (fun t => U i t ω) :=
    hY.continuous.mono fun _ hc => (hU i).comp hc
  have hb (i : Fin n) : ∀ᵐ ω ∂μ, ∀ u v,
      IntervalIntegrable (fun r : ℝ => b i r.toNNReal ω) volume u v :=
    hY.driftIntegrable.mono fun ω hω u v =>
      (intervalIntegrable_of_nonneg_endpoints (g := fun t => b i t ω) (fun t => hω t i) u).symm.trans
        (intervalIntegrable_of_nonneg_endpoints (g := fun t => b i t ω) (fun t => hω t i) v)
  have hEq (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t,
      U i t ω - U i 0 ω =
        LaguerreGeneral.Internal.continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
          (D.coordinateIncrementIndependent i) K hKAdapt hKCont t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b i r.toNNReal ω := by
    have hIto := LocalIto.eq_const (D.brownian i) D.filtration (D.adapted i)
      (D.coordinateIncrementIndependent i) K hKAdapt hKCont (Real.sqrt 2)
      (Eventually.of_forall fun _ _ => rfl)
    filter_upwards [hY.initial, hY.equation, hIto] with ω h0 he hi
    have h0i : U i 0 ω = y.val i := congrArg (fun z : Chamber n => z.val i) h0
    intro t
    rw [h0i, hi t]
    have h := he t i
    change U i t ω = _ at h
    linarith only [h]
  have hcomp (i : Fin n) := LocalIto.scalar_comp (D.brownian i) D.filtration (D.adapted i)
    (D.coordinateIncrementIndependent i) (U i) (b i) K (hUa i) (hUc i) (hb i)
    hKAdapt hKCont (hEq i) Real.sinh Real.contDiff_sinh
  choose hLa hLc hcomp' using hcomp
  have hNoise (i : Fin n) : (fun t ω => deriv Real.sinh (U i t ω) * K t ω) =
      (fun t ω => sigma ((X t ω).val i)) := funext fun t => funext fun ω => sinh_diffusion _
  have hIa (i : Fin n) : StronglyAdapted D.filtration (fun t ω => sigma ((X t ω).val i)) := by
    rw [← hNoise i]
    exact hLa i
  have hIc (i : Fin n) : ∀ᵐ ω ∂μ, Continuous (fun t => sigma ((X t ω).val i)) := by
    have hsigma : Continuous sigma := by unfold sigma a; fun_prop
    exact hY.continuous.mono fun _ hc =>
      hsigma.comp ((hU i).comp ((continuous_sinhChamber n).comp hc))
  have hcNoise (i : Fin n) :=
    LaguerreGeneral.Internal.LocalItoLocality.continuousLocalIto_indistinguishable
      (D.brownian i) D.filtration (D.adapted i) (D.coordinateIncrementIndependent i)
      (fun t ω => deriv Real.sinh (U i t ω) * K t ω)
      (fun t ω => sigma ((X t ω).val i)) (hLa i) (hIa i) (hLc i) (hIc i)
      (Eventually.of_forall fun ω t => congrFun (congrFun (hNoise i) t) ω)
  have hDrift (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t : Time,
      IntervalIntegrable (fun r : ℝ => particleDrift s n i (X r.toNNReal ω)) volume 0 (t : ℝ) ∧
      (∫ r in Ioc (0 : ℝ) (t : ℝ), particleDrift s n i (X r.toNNReal ω)) =
        (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv Real.sinh (U i r.toNNReal ω) * b i r.toNNReal ω) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ),
          iteratedDeriv 2 Real.sinh (U i r.toNNReal ω) * K r.toNNReal ω ^ 2 := by
    filter_upwards [hY.driftIntegrable, hY.strict, hUc i] with ω hbi hs hc
    intro t
    have hUω := hc.comp continuous_real_toNNReal
    have hd : deriv Real.sinh = Real.cosh := funext fun z => (Real.hasDerivAt_sinh z).deriv
    have hDint : IntegrableOn (fun r : ℝ => deriv Real.sinh (U i r.toNNReal ω) *
        b i r.toNNReal ω) (Ioc (0 : ℝ) (t : ℝ)) volume := by
      apply ((hbi t i).continuousOn_mul ?_).1
      rw [hd]
      exact (Real.continuous_cosh.comp hUω).continuousOn
    have hK₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hQcont : Continuous (fun r : ℝ => iteratedDeriv 2 Real.sinh (U i r.toNNReal ω) *
        K r.toNNReal ω ^ 2) := by
      simp only [sinh_iteratedDeriv_two, K, hK₂]
      exact (Real.continuous_sinh.comp hUω).mul continuous_const
    have hQint := (hQcont.intervalIntegrable (μ := volume) (0 : ℝ) (t : ℝ)).1
    have hAE : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (t : ℝ)), Strict (Y r.toNNReal ω) :=
      ae_mono (Measure.restrict_mono (show Ioc (0 : ℝ) (t : ℝ) ⊆ Ioi (0 : ℝ)
        from fun r hr => hr.1) le_rfl) hs
    have he : (fun r : ℝ => particleDrift s n i (X r.toNNReal ω)) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) (t : ℝ))]
        (fun r => deriv Real.sinh (U i r.toNNReal ω) * b i r.toNNReal ω +
          (1 / 2 : ℝ) * (iteratedDeriv 2 Real.sinh (U i r.toNNReal ω) * K r.toNNReal ω ^ 2)) := by
      filter_upwards [hAE] with r hr
      have h := sinh_particleDrift s i (Y r.toNNReal ω) hr
      simp only [hd, sinh_iteratedDeriv_two, K, hK₂, additiveParticleDrift, U, b, X]
      linarith only [h]
    have hsum := hDint.add (hQint.const_mul (1 / 2 : ℝ))
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      (hsum.congr he.symm), ?_⟩
    rw [integral_congr_ae he, integral_add hDint (hQint.const_mul _), integral_const_mul]
  refine ⟨⟨hY.initial.mono (fun _ h => congrArg sinhChamber h),
    (fun t => (continuous_sinhChamber n).comp_stronglyMeasurable (hY.adapted t)),
    hY.continuous.mono (fun _ hc => (continuous_sinhChamber n).comp hc), hIa, hIc, ?_, ?_⟩,
    hY.strict.mono fun _ hω => hω.mono fun _ hr => Real.sinh_strictMono.comp hr⟩
  · filter_upwards [ae_all_iff.mpr hDrift] with ω hω
    intro t i
    exact intervalIntegrable_of_nonneg_endpoints
      (g := fun t => particleDrift s n i (X t ω)) (fun u => (hω i u).1) t
  · filter_upwards [hY.initial, ae_all_iff.mpr hDrift, ae_all_iff.mpr hcomp', ae_all_iff.mpr hcNoise]
      with ω h0 hδ hc hi
    intro t i
    have h := hc i t
    rw [hi i t] at h
    have h0i : U i 0 ω = y.val i := congrArg (fun z : Chamber n => z.val i) h0
    rw [h0i] at h
    change (X t ω).val i - (sinhChamber y).val i = _ at h
    linarith only [h, (hδ i t).2]

/-- Remaining existence input for the singular equation, expressed with constant noise. -/
def AdditiveSingularStartInput : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (D : BrownianBasis n Ω μ) (y : Chamber n), ∃ Y : Time → Ω → Chamber n,
        IsAdditiveHPSolution s D y Y ∧ ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω)

theorem singularStartInput_iff_additive : SingularStartInput.{u} ↔ AdditiveSingularStartInput.{u} := by
  constructor
  · intro h s n hn Ω _ μ _ D y
    obtain ⟨X, hX, hEntry, _⟩ := h s n hn Ω μ D (sinhChamber y)
    have h := isAdditiveHPSolution_arsinh D hX
    rw [arsinhChamber_sinhChamber] at h
    exact ⟨_, h, hEntry.mono fun _ hω t ht => Real.arsinh_strictMono.comp (hω t ht)⟩
  · intro h s n hn Ω _ μ _ D x
    obtain ⟨Y, hY, hEntry⟩ := h s n hn Ω μ D (arsinhChamber x)
    have h := isHPSolution_sinh D hY
    rw [sinhChamber_arsinhChamber] at h
    exact ⟨_, h, hEntry.mono (fun _ hω t ht => Real.sinh_strictMono.comp (hω t ht)),
      fun _ hX => isHPSolution_pathwise_unique D h hX⟩

end HuaPickrell
