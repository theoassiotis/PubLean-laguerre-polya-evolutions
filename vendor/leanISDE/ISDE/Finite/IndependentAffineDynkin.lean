import ISDE.Finite.IndependentAffineDiffusions
import ISDE.Finite.ScalarAffineDynkin
import InterlacingDiffusions.Stochastic.VectorItoFiniteVariationLocal
import InterlacingDiffusions.Stochastic.BrownianBlockIto

/-! Dynkin's formula on the actual independent scalar product in (77).
Its Itô integrals are taken in the joint product Brownian filtration. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace ISDE.Finite

set_option backward.isDefEq.respectTransparency false

open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def independentAffineBasis (D : SourceBrownianBasis 1 Ω P) (N : ℕ) :
    SourceBrownianBasis N (Fin N → Ω) (Measure.pi fun _ => P) :=
  FiniteProductBrownianBasis.basis N (D.brownian 0)
    (fun t => ((D.adapted 0 t).mono (D.filtration.le t)).measurable)

private noncomputable def oneDriverBasis {d : ℕ}
    (D : SourceBrownianBasis d Ω P) (i : Fin d) : SourceBrownianBasis 1 Ω P where
  B _ := D.B i
  brownian _ := D.brownian i
  filtration := D.filtration
  adapted _ := D.adapted i
  independent _ := D.independent i
  cross _ _ h := False.elim (h (Subsingleton.elim _ _))
  joint _ _ h := False.elim (h (Subsingleton.elim _ _))

/-- The generator of the independent affine system in full real coordinates. -/
noncomputable def independentAffineGenerator (b : ℝ) (f : (Fin N → ℝ) → ℝ)
    (z : Fin N → ℝ) : ℝ :=
  (∑ i, vectorPartial f i z * (b * z i + 1 / 2)) +
    (1 / 2 : ℝ) * ∑ i, vectorSecondPartial f i i z * (z i)^2

theorem independentAffineGenerator_eq_independentGenerator (η : ℝ)
    (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (z : Fin N → ℝ) :
    independentAffineGenerator (1-η/2-(N:ℝ)) f z = independentGenerator η f z := by
  simp only [independentAffineGenerator, independentGenerator, scalarGenerator,
    vectorPartial_eq_deriv_update _ (hf.differentiable (by norm_num)),
    vectorSecondPartial_diag_eq_deriv_deriv_update _ hf, iteratedDeriv_succ, iteratedDeriv_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem continuous_independentAffineCoordDrift (b : ℝ) (i : Fin N) :
    Continuous (fun z : Fin N → ℝ => b * z i + 1 / 2) := by
  have h₁ : Continuous (fun z : Fin N → ℝ => z i) := continuous_apply i
  have h₂ : Continuous (fun _ : Fin N → ℝ => (1 / 2 : ℝ)) := continuous_const
  exact (h₁.const_mul b).add h₂

theorem continuous_independentAffineGenerator (b : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (independentAffineGenerator b f) := by
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    exact (vectorPartial_continuous f hf i).mul (continuous_independentAffineCoordDrift b i)
  · exact (continuous_finsetSum _ fun i _ =>
      (vectorSecondPartial_continuous f hf i i).mul ((continuous_apply i).pow 2)).const_mul _

theorem ae_independentAffineProcess_zero (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (x : Fin N → ℝ) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin N => P), independentAffineProcess D b x 0 w = x := by
  let E := independentAffineBasis D N
  have hi (i : Fin N) : ∀ᵐ w ∂(Measure.pi fun _ : Fin N => P),
      independentAffineProcess D b x 0 w i = x i :=
    ae_scalarAffineProcess_initial b (x i) (E.brownian i).cont (E.brownian i).eval_zero_ae_eq_zero
  exact (ae_all_iff.mpr hi).mono fun _ hw => funext hw

set_option maxHeartbeats 1600000 in
/-- Dynkin's identity for the actual independent product, with bounded test,
diffusion integrands and generator. -/
theorem independentAffineProcess_dynkin (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (x : Fin N → ℝ) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (Cf Cσ CL : ℝ≥0) (hb : ∀ z, ‖f z‖ ≤ (Cf:ℝ))
    (hσ : ∀ i z, ‖vectorPartial f i z * z i‖ ≤ (Cσ:ℝ))
    (hL : ∀ z, ‖independentAffineGenerator b f z‖ ≤ (CL:ℝ)) :
    let μ := Measure.pi (fun _ : Fin N => P)
    let X := independentAffineProcess D b x
    (∫ w, f (X T w) ∂μ) = f x +
      ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ w, independentAffineGenerator b f (X r.toNNReal w) ∂μ := by
  dsimp only
  let μ := Measure.pi (fun _ : Fin N => P)
  let E := independentAffineBasis D N
  let X := independentAffineProcess D b x
  let a : ℝ≥0 → (Fin N → Ω) → Fin N → ℝ := fun t w i => b * X t w i + 1 / 2
  have hXa : StronglyAdapted E.filtration X := fun t =>
    (measurable_independentAffineProcess_natural D b x t).stronglyMeasurable
  have hXc : ∀ᵐ w ∂μ, Continuous (fun t => X t w) := ae_continuous_independentAffineProcess D b x
  have hX0 : ∀ᵐ w ∂μ, X 0 w = x := ae_independentAffineProcess_zero D b x
  have hAi (i : Fin N) : ∀ᵐ w ∂μ, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal w i) volume s t :=
    hXc.mono fun w hw s t => (((((continuous_apply i).comp hw).const_mul b).add continuous_const).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hKa (i : Fin N) : StronglyAdapted E.filtration (fun t w => X t w i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hKc (i : Fin N) : ∀ᵐ w ∂μ, Continuous (fun t => X t w i) :=
    hXc.mono fun _ hc => (continuous_apply i).comp hc
  have hXI (i : Fin N) (t : ℝ≥0) :
      (fun w => X t w i - X 0 w i - (∫ r in Ioc (0:ℝ) (t:ℝ), a r.toNNReal w i) - (0 - 0)) =ᵐ[μ]
        continuousLocalIto (E.brownian i) E.filtration (E.adapted i) (E.independent i)
          (fun u w => X u w i) (hKa i) (hKc i) t := by
    have h := scalarAffineProcess_sde (oneDriverBasis E i) b (x i)
    filter_upwards [h, hX0] with w hw h0
    have hh := hw t
    change X t w i = x i + (∫ r in Ioc (0:ℝ) (t:ℝ), a r.toNNReal w i) +
      continuousLocalIto (E.brownian i) E.filtration (E.adapted i) (E.independent i)
        (fun u w => X u w i) (hKa i) (hKc i) t w at hh
    rw [h0]
    linarith only [hh]
  let l : Fin N → (Fin N → Ω) → StieltjesFunction ℝ≥0 := fun _ _ => 0
  have hlc : ∀ i, ∀ᵐ w ∂μ, Continuous (l i w) := fun _ =>
    Eventually.of_forall fun _ => continuous_const
  have hl0 : ∀ i, ∀ᵐ w ∂μ, l i w 0 = 0 := fun _ =>
    Eventually.of_forall fun _ => rfl
  have hRa : ∀ i, StronglyAdapted E.filtration (fun t w => l i w t - l i w t) :=
    fun _ _ => by simp only [sub_self]; exact stronglyMeasurable_const
  obtain ⟨J, hJ, hEq⟩ := vector_ito_C2_finiteVariation_continuous
    E.B E.brownian E.filtration E.adapted E.independent E.cross E.joint
      X a X hXa hXc hAi hKa hKc l l hlc hlc hl0 hl0 hRa hXI f hf
  let k : ℕ := ⌈(Cσ:ℝ)⌉₊
  have hJint (i : Fin N) : Integrable (J i T) μ ∧ (∫ w, J i T w ∂μ) = 0 := by
    obtain ⟨_, _, G, hG, hJG⟩ := hJ i
    have hCut : J i T =ᵐ[μ] G k T := by
      filter_upwards [hJG] with w hw
      exact hw T k (fun s _ => (hσ i (X s w)).trans (Nat.le_ceil _)) T le_rfl
    refine ⟨((hG k).2.2.2.1 T).integrable (by norm_num) |>.congr hCut.symm, ?_⟩
    exact (integral_congr_ae hCut).trans
      (ito_terminal_characterization_zero_mean (E.brownian i).toIsPreBrownianReal
        E.filtration (E.adapted i) (E.independent i) _ (G k) (hG k).2.1 (hG k).2.2.2.2 T)
  let L := fun t w => independentAffineGenerator b f (X t w)
  let A := fun w => ∫ r in Ioc (0:ℝ) (T:ℝ), L r.toNNReal w
  have hLc := continuous_independentAffineGenerator b hf
  have hLI := integrable_horizonIntegrand_of_bound (fun t => hLc.comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => hLc.comp hc) CL T (fun _ w => hL _)
  have hA : Integrable A μ := by
    simpa only [A, horizonIntegrand_integral_left] using hLI.integral_prod_right
  have hJF : Integrable (fun w => ∑ i, J i T w) μ :=
    integrable_finsetSum _ fun i _ => (hJint i).1
  have hF (t : ℝ≥0) : Integrable (fun w => f (X t w)) μ :=
    (integrable_const (Cf:ℝ)).mono'
      (hf.continuous.comp_stronglyMeasurable ((hXa t).mono (E.filtration.le t))).aestronglyMeasurable
      (Eventually.of_forall fun _ => hb _)
  have hPath : (fun w => f (X T w)) =ᵐ[μ] fun w => f x + (∑ i, J i T w) + A w := by
    filter_upwards [hEq, hX0, hXc] with w hw h0 hc
    have h := hw T
    rw [h0] at h
    have hIn {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) :
        IntegrableOn (fun r : ℝ => g (X r.toNNReal w)) (Ioc (0:ℝ) (T:ℝ)) :=
      ((hg.comp (hc.comp continuous_real_toNNReal)).intervalIntegrable _ _).1
    have hD (i : Fin N) := (vectorPartial_continuous f hf i).mul
      (continuous_independentAffineCoordDrift b i)
    have hQ (i : Fin N) := (vectorSecondPartial_continuous f hf i i).mul ((continuous_apply i).pow 2)
    have hAeq : A w =
        (∑ i, ∫ r in Ioc (0:ℝ) (T:ℝ), vectorPartial f i (X r.toNNReal w) * a r.toNNReal w i) +
        (1/2:ℝ) * ∑ i, ∫ r in Ioc (0:ℝ) (T:ℝ),
          vectorSecondPartial f i i (X r.toNNReal w) * X r.toNNReal w i ^ 2 := by
      change (∫ r in Ioc (0:ℝ) (T:ℝ), independentAffineGenerator b f (X r.toNNReal w)) = _
      unfold independentAffineGenerator
      let I := Ioc (0:ℝ) (T:ℝ)
      have ha (i : Fin N) : IntegrableOn
          (fun r : ℝ => vectorPartial f i (X r.toNNReal w) * a r.toNNReal w i) I := hIn (hD i)
      have hq (i : Fin N) : IntegrableOn
          (fun r : ℝ => vectorSecondPartial f i i (X r.toNNReal w) * X r.toNNReal w i ^ 2) I := hIn (hQ i)
      have has : IntegrableOn
          (fun r : ℝ => ∑ i, vectorPartial f i (X r.toNNReal w) * (b * X r.toNNReal w i + 1/2)) I :=
        integrable_finsetSum _ fun i _ => ha i
      have hqs : IntegrableOn (fun r : ℝ => (1/2:ℝ) * ∑ i,
          vectorSecondPartial f i i (X r.toNNReal w) * X r.toNNReal w i ^ 2) I :=
        (integrable_finsetSum _ fun i _ => hq i).const_mul _
      rw [integral_add has hqs, integral_const_mul, integral_finsetSum _ (fun i _ => ha i),
        integral_finsetSum _ (fun i _ => hq i)]
    simp only [sub_self, Finset.sum_const_zero, add_zero] at h
    rw [hAeq]
    linarith only [h]
  have hJsum : (∫ w, ∑ i, J i T w ∂μ) = 0 := by
    rw [integral_finsetSum univ (fun i _ => (hJint i).1)]
    simp only [fun i => (hJint i).2, Finset.sum_const_zero]
  have hAintegral : (∫ w, A w ∂μ) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ w, L r.toNNReal w ∂μ := by
    rw [← integral_indicator measurableSet_Ioc]
    simpa only [A, horizonIntegrand_integral_left, horizonIntegrand_integral_right] using
      (integral_integral_swap (f := fun r w => horizonIntegrand L T (r,w)) hLI).symm
  have hConst : Integrable (fun _ : Fin N → Ω => f x) μ := integrable_const _
  calc
    (∫ w, f (X T w) ∂μ) = ∫ w, f x + (∑ i, J i T w) + A w ∂μ :=
      integral_congr_ae hPath
    _ = (∫ w, f x + (∑ i, J i T w) ∂μ) + ∫ w, A w ∂μ :=
      integral_add (hConst.add hJF) hA
    _ = f x + ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ w, L r.toNNReal w ∂μ := by
      rw [integral_add hConst hJF, integral_const, hJsum, add_zero, hAintegral]
      simp

end ISDE.Finite
