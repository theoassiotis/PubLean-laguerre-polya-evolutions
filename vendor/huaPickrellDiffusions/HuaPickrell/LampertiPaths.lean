module

public import HuaPickrell.Lamperti
public import HuaPickrell.LocalIto
import Mathlib.Tactic

/-! Forward stochastic coordinate change for the actual Hua–Pickrell trajectories. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace HuaPickrell

private theorem strict_arsinhChamber {n : ℕ} {x : Chamber n} (hx : Strict x) :
    Strict (arsinhChamber x) :=
  Real.arsinh_strictMono.comp hx

@[expose] noncomputable def additiveParticleDrift {n : ℕ} (s : ℂ) (i : Fin n) (y : Chamber n) : ℝ :=
  reciprocalDrift i y.val + lampertiRemainder s n i y.val

set_option backward.isDefEq.respectTransparency false in
/-- Each original solution has the additive-noise representation on one event for all
coordinates and times. The strict chamber is needed only almost everywhere in drift time. -/
theorem arsinh_equation_of_isHPSolution {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (D : BrownianBasis n Ω μ)
    {s : ℂ} {x : Chamber n} {X : Time → Ω → Chamber n} (hX : IsHPSolution s D x X) :
    ∀ᵐ ω ∂μ, ∀ (t : Time) i,
      IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i
        (arsinhChamber (X r.toNNReal ω))) volume 0 (t : ℝ) ∧
      (arsinhChamber (X t ω)).val i = (arsinhChamber x).val i +
        Real.sqrt 2 * (D.B i t ω - D.B i 0 ω) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (arsinhChamber (X r.toNNReal ω)) := by
  classical
  obtain ⟨hS, hStrict⟩ := hX
  let Z := fun (i : Fin n) t ω => (X t ω).val i
  let b := fun (i : Fin n) t ω => particleDrift s n i (X t ω)
  let K := fun (i : Fin n) t ω => sigma (Z i t ω)
  have hZ (i : Fin n) : Continuous (fun z : Chamber n => z.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hZa (i : Fin n) : StronglyAdapted D.filtration (Z i) :=
    fun t => (hZ i).comp_stronglyMeasurable (hS.adapted t)
  have hZc (i : Fin n) : ∀ᵐ ω ∂μ, Continuous (fun t => Z i t ω) :=
    hS.continuous.mono fun _ hc => (hZ i).comp hc
  have hb (i : Fin n) : ∀ᵐ ω ∂μ, ∀ u v,
      IntervalIntegrable (fun r : ℝ => b i r.toNNReal ω) volume u v :=
    hS.driftIntegrable.mono fun _ hi u v => (hi u i).symm.trans (hi v i)
  have hEq (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t,
      Z i t ω - Z i 0 ω =
        LaguerreGeneral.Internal.continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
          (D.coordinateIncrementIndependent i) (K i)
          (hS.integrandAdapted i) (hS.integrandContinuous i) t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b i r.toNNReal ω := by
    filter_upwards [hS.initial, hS.equation] with ω h0 he
    have h0i := congrArg (fun z : Chamber n => z.val i) h0
    intro t
    change _ - (X 0 ω).val i = _
    rw [h0i]
    have h := he t i
    change (X t ω).val i = _ at h
    change (X t ω).val i - x.val i = _
    linarith only [h]
  have hNoise (z : ℝ) : deriv Real.arsinh z * sigma z = Real.sqrt 2 := by
    obtain ⟨y, rfl⟩ := Real.sinh_surjective z
    exact lamperti_diffusion y
  have hcomp (i : Fin n) := LocalIto.scalar_comp (D.brownian i) D.filtration (D.adapted i)
    (D.coordinateIncrementIndependent i) (Z i) (b i) (K i)
    (hZa i) (hZc i) (hb i) (hS.integrandAdapted i) (hS.integrandContinuous i) (hEq i)
    Real.arsinh Real.contDiff_arsinh
  choose hLa hLc hcomp' using hcomp
  have hIto (i : Fin n) := LocalIto.eq_const (D.brownian i) D.filtration (D.adapted i)
    (D.coordinateIncrementIndependent i) (fun t ω => deriv Real.arsinh (Z i t ω) * K i t ω)
    (hLa i) (hLc i) (Real.sqrt 2) (Eventually.of_forall fun ω t => hNoise (Z i t ω))
  filter_upwards [hS.initial, hStrict, ae_all_iff.mpr hcomp', ae_all_iff.mpr hIto,
    hS.continuous, hS.driftIntegrable] with ω h0 hstr hc hi hpath hbω
  intro t i
  have hDint : IntegrableOn (fun r : ℝ => deriv Real.arsinh (Z i r.toNNReal ω) *
      b i r.toNNReal ω) (Ioc (0 : ℝ) (t : ℝ)) volume := by
    apply ((hbω t i).continuousOn_mul ?_).1
    have hd : Continuous (deriv Real.arsinh) := (Real.contDiff_arsinh (n := 2)).continuous_deriv (by norm_num)
    exact (hd.comp ((hZ i).comp (hpath.comp continuous_real_toNNReal))).continuousOn
  have hQcont : Continuous (fun r : ℝ => iteratedDeriv 2 Real.arsinh (Z i r.toNNReal ω) *
      K i r.toNNReal ω ^ 2) := by
    have hZω := (hZ i).comp (hpath.comp continuous_real_toNNReal)
    have hdd : Continuous (iteratedDeriv 2 Real.arsinh) :=
      Real.contDiff_arsinh.continuous_iteratedDeriv' 2
    have hKω : Continuous (fun r : ℝ => K i r.toNNReal ω) := by
      change Continuous (fun r : ℝ => sigma (Z i r.toNNReal ω))
      unfold sigma a
      exact Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add (hZω.pow 2)))
    exact (hdd.comp hZω).mul (hKω.pow 2)
  have hQint := (hQcont.intervalIntegrable (μ := volume) (0 : ℝ) (t : ℝ)).1
  have hAE := ae_mono (Measure.restrict_mono (show Ioc (0 : ℝ) (t : ℝ) ⊆ Ioi (0 : ℝ)
    from fun r hr => hr.1) le_rfl) hstr
  have he : (fun r : ℝ => additiveParticleDrift s i (arsinhChamber (X r.toNNReal ω))) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) (t : ℝ))]
      (fun r => deriv Real.arsinh (Z i r.toNNReal ω) * b i r.toNNReal ω +
        (1 / 2 : ℝ) * (iteratedDeriv 2 Real.arsinh (Z i r.toNNReal ω) * K i r.toNNReal ω ^ 2)) := by
    filter_upwards [hAE] with r hr
    let y := arsinhChamber (X r.toNNReal ω)
    have hd := lamperti_particleDrift s i y (strict_arsinhChamber hr)
    have hs : Real.sinh (y.val i) = Z i r.toNNReal ω := Real.sinh_arsinh _
    rw [hs, sinhChamber_arsinhChamber] at hd
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have ha : 0 ≤ 2 * a (Z i r.toNNReal ω) := by unfold a; positivity
    simp only [K, sigma, Real.sq_sqrt ha]
    change additiveParticleDrift s i y = _
    unfold additiveParticleDrift
    dsimp only [b]
    linarith only [hd]
  have hsum := hDint.add (hQint.const_mul (1 / 2 : ℝ))
  have hDR : (∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i
        (arsinhChamber (X r.toNNReal ω))) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv Real.arsinh (Z i r.toNNReal ω) * b i r.toNNReal ω) +
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ),
        iteratedDeriv 2 Real.arsinh (Z i r.toNNReal ω) * K i r.toNNReal ω ^ 2 := by
    rw [integral_congr_ae he, integral_add hDint (hQint.const_mul _), integral_const_mul]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
    (hsum.congr he.symm), ?_⟩
  have h := hc i t
  rw [hi i t] at h
  have h0i := congrArg (fun z : Chamber n => z.val i) h0
  change (X 0 ω).val i = x.val i at h0i
  change Real.arsinh ((X t ω).val i) - Real.arsinh ((X 0 ω).val i) = _ at h
  rw [h0i] at h
  change Real.arsinh ((X t ω).val i) = Real.arsinh (x.val i) + _ + _
  linarith only [h, hDR]

end HuaPickrell
