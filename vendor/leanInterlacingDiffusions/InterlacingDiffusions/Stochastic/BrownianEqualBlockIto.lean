module

public import InterlacingDiffusions.Stochastic.BrownianBlockIto

/-! Actual equal-level backward Brownian block tests for canonical local Itô
calculus, retaining the strict cumulative indicator through the actual kernel.
The empty spatial case is included. No transition law is identified. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Equal-level spatial coordinate set, including the empty case `n = 0`. -/
abbrev BrownianEqualBlockCoordinate (n : ℕ) := Fin n ⊕ Fin n

/-- Actual time-reversed, globally smooth equal Brownian block test. -/
def brownianEqualBlockItoTest {n : ℕ} (ε D : ℝ) (xp yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) : ℝ :=
  brownianEqualBlockHeatExtension ε (D - v (Sum.inl ()))
    (fun i => v (Sum.inr (Sum.inl i))) xp (fun j => v (Sum.inr (Sum.inr j))) yp

/-- Empty equal-size blocks give the determinant one. The ordinary time
coordinate remains, and there is no nonempty spatial-coordinate assumption. -/
theorem brownianEqualBlockItoTest_zero_size (ε D : ℝ) (xp yp : Fin 0 → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate 0) → ℝ) :
    brownianEqualBlockItoTest ε D xp yp v = 1 := by
  unfold brownianEqualBlockItoTest brownianEqualBlockHeatExtension brownianEqualBlockHeat
    brownianEqualBlockDensity BlockFormula.equalDensity
  exact Matrix.det_isEmpty

open scoped ContDiff in
set_option backward.isDefEq.respectTransparency false in
/-- Global smoothness of the actual augmented backward test. -/
theorem contDiff_brownianEqualBlockItoTest {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ) :
    ContDiff ℝ ∞ (brownianEqualBlockItoTest ε D xp yp) := by
  unfold brownianEqualBlockItoTest
  have hm : ContDiff ℝ ∞ (fun v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ =>
      (D - v (Sum.inl ()), (fun i => v (Sum.inr (Sum.inl i))), xp,
        (fun j => v (Sum.inr (Sum.inr j))), yp)) := by
    apply (contDiff_const.sub (contDiff_apply ℝ (fun _ => ℝ) (Sum.inl ()))).prodMk
    apply (contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ => ℝ) (Sum.inr (Sum.inl i)))).prodMk
    apply contDiff_const.prodMk
    exact (contDiff_pi.mpr (fun j => contDiff_apply ℝ (fun _ => ℝ) (Sum.inr (Sum.inr j)))).prodMk contDiff_const
  have hc := (contDiff_brownianEqualBlockHeatExtension n hε).comp hm
  convert hc using 1
  ext v
  rfl

private theorem brownianEqualBlockItoTest_update_X {n : ℕ} (ε D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (i : Fin n) (r : ℝ) :
    brownianEqualBlockItoTest ε D xp yp (Function.update v (Sum.inr (Sum.inl i)) r) =
      brownianEqualBlockHeatExtension ε (D - v (Sum.inl ()))
        (Function.update (fun k => v (Sum.inr (Sum.inl k))) i r) xp
        (fun j => v (Sum.inr (Sum.inr j))) yp := by
  unfold brownianEqualBlockItoTest
  congr 1
  simp
  rfl

private theorem brownianEqualBlockItoTest_update_Y {n : ℕ} (ε D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (i : Fin n) (r : ℝ) :
    brownianEqualBlockItoTest ε D xp yp (Function.update v (Sum.inr (Sum.inr i)) r) =
      brownianEqualBlockHeatExtension ε (D - v (Sum.inl ()))
        (fun k => v (Sum.inr (Sum.inl k))) xp
        (Function.update (fun j => v (Sum.inr (Sum.inr j))) i r) yp := by
  unfold brownianEqualBlockItoTest
  congr 1
  simp
  rfl

/-- The actual top-coordinate Fréchet partial is its actual scalar update derivative. -/
theorem brownianEqualBlockItoTest_partial_X {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (i : Fin n) :
    vectorPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr (Sum.inl i)) v =
      deriv (fun r => brownianEqualBlockHeatExtension ε (D - v (Sum.inl ()))
        (Function.update (fun k => v (Sum.inr (Sum.inl k))) i r) xp
        (fun j => v (Sum.inr (Sum.inr j))) yp) (v (Sum.inr (Sum.inl i))) := by
  rw [vectorPartial_eq_deriv_update _ ((contDiff_brownianEqualBlockItoTest hε D xp yp).differentiable (by norm_num))]
  rw [show (fun r => brownianEqualBlockItoTest ε D xp yp (Function.update v (Sum.inr (Sum.inl i)) r)) = _
    from funext (brownianEqualBlockItoTest_update_X ε D xp yp v i)]

/-- The actual bottom-coordinate Fréchet partial is its actual scalar update derivative. -/
theorem brownianEqualBlockItoTest_partial_Y {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (i : Fin n) :
    vectorPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr (Sum.inr i)) v =
      deriv (fun r => brownianEqualBlockHeatExtension ε (D - v (Sum.inl ()))
        (fun k => v (Sum.inr (Sum.inl k))) xp
        (Function.update (fun j => v (Sum.inr (Sum.inr j))) i r) yp) (v (Sum.inr (Sum.inr i))) := by
  rw [vectorPartial_eq_deriv_update _ ((contDiff_brownianEqualBlockItoTest hε D xp yp).differentiable (by norm_num))]
  rw [show (fun r => brownianEqualBlockItoTest ε D xp yp (Function.update v (Sum.inr (Sum.inr i)) r)) = _
    from funext (brownianEqualBlockItoTest_update_Y ε D xp yp v i)]

/-- The actual top Hessian diagonal is its actual scalar second update derivative. -/
theorem brownianEqualBlockItoTest_secondPartial_X {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (i : Fin n) :
    vectorSecondPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) v =
      deriv (deriv (fun r => brownianEqualBlockHeatExtension ε (D - v (Sum.inl ()))
        (Function.update (fun k => v (Sum.inr (Sum.inl k))) i r) xp
        (fun j => v (Sum.inr (Sum.inr j))) yp)) (v (Sum.inr (Sum.inl i))) := by
  rw [vectorSecondPartial_diag_eq_deriv_deriv_update _
    ((contDiff_brownianEqualBlockItoTest hε D xp yp).of_le (by norm_num))]
  rw [show (fun r => brownianEqualBlockItoTest ε D xp yp (Function.update v (Sum.inr (Sum.inl i)) r)) = _
    from funext (brownianEqualBlockItoTest_update_X ε D xp yp v i)]

/-- The actual bottom Hessian diagonal is its actual scalar second update derivative. -/
theorem brownianEqualBlockItoTest_secondPartial_Y {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (i : Fin n) :
    vectorSecondPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) v =
      deriv (deriv (fun r => brownianEqualBlockHeatExtension ε (D - v (Sum.inl ()))
        (fun k => v (Sum.inr (Sum.inl k))) xp
        (Function.update (fun j => v (Sum.inr (Sum.inr j))) i r) yp)) (v (Sum.inr (Sum.inr i))) := by
  rw [vectorSecondPartial_diag_eq_deriv_deriv_update _
    ((contDiff_brownianEqualBlockItoTest hε D xp yp).of_le (by norm_num))]
  rw [show (fun r => brownianEqualBlockItoTest ε D xp yp (Function.update v (Sum.inr (Sum.inr i)) r)) = _
    from funext (brownianEqualBlockItoTest_update_Y ε D xp yp v i)]

open scoped ContDiff in
/-- Physical time differentiates the remaining-time kernel with negative sign. -/
theorem brownianEqualBlockItoTest_partial_time {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) :
    vectorPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inl ()) v =
      -deriv (fun s => brownianEqualBlockHeatExtension ε s
        (fun i => v (Sum.inr (Sum.inl i))) xp (fun j => v (Sum.inr (Sum.inr j))) yp)
        (D - v (Sum.inl ())) := by
  let G : ℝ → ℝ := fun s => brownianEqualBlockHeatExtension ε s
    (fun i => v (Sum.inr (Sum.inl i))) xp (fun j => v (Sum.inr (Sum.inr j))) yp
  have hm : ContDiff ℝ ∞ (fun s : ℝ =>
      (s, (fun i => v (Sum.inr (Sum.inl i))), xp, (fun j => v (Sum.inr (Sum.inr j))), yp)) := by fun_prop
  have hc := (contDiff_brownianEqualBlockHeatExtension n hε).comp hm
  have hG : ContDiff ℝ ∞ G := by
    convert hc using 1
    ext s
    rfl
  have hd := ((hG.differentiable (by norm_num)) (D - v (Sum.inl ()))).hasDerivAt
  have hr := hd.comp (v (Sum.inl ()))
    ((hasDerivAt_const (v (Sum.inl ())) D).sub (hasDerivAt_id (v (Sum.inl ()))))
  have he : (fun r => brownianEqualBlockItoTest ε D xp yp (Function.update v (Sum.inl ()) r)) =
      (fun r => G (D - r)) := by
    ext r
    simp [brownianEqualBlockItoTest, G]
  rw [vectorPartial_eq_deriv_update _
    ((contDiff_brownianEqualBlockItoTest hε D xp yp).differentiable (by norm_num)), he]
  simpa [G, Function.comp_def] using hr.deriv

/-- The actual augmented backward generator vanishes precisely on the positive
working band. There is no all-future generator-zero premise. -/
theorem brownianEqualBlockItoTest_generator_zero {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (ht : 2 * ε < D - v (Sum.inl ())) :
    timeSpaceGenerator (brownianEqualBlockItoTest ε D xp yp) (fun _ => 0) (fun _ => 1) v = 0 := by
  unfold timeSpaceGenerator
  simp only [mul_zero, Finset.sum_const_zero, add_zero, one_pow, mul_one]
  rw [brownianEqualBlockItoTest_partial_time hε D xp yp v, Fintype.sum_sum_type]
  simp_rw [brownianEqualBlockItoTest_secondPartial_X hε D xp yp v,
    brownianEqualBlockItoTest_secondPartial_Y hε D xp yp v]
  rw [brownianEqualBlockHeatExtension_heat hε ht]
  ring

/-- The actual top-coordinate partial vanishes at any X/Y contact, for every
physical time in the global extension. -/
theorem brownianEqualBlockItoTest_neumann {n : ℕ} {ε : ℝ} (hε : 0 < ε) (D : ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (v : (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ)
    (i : Fin n) (j : Fin n) (hxy : v (Sum.inr (Sum.inl i)) = v (Sum.inr (Sum.inr j))) :
    vectorPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr (Sum.inl i)) v = 0 := by
  rw [brownianEqualBlockItoTest_partial_X hε D xp yp v i]
  exact deriv_brownianEqualBlockHeatExtension_reflecting hε _ _ xp _ yp i j hxy

private theorem brownianEqualBlockItoTest_prefix_drift_zero {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (D : ℝ) (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (V : ℝ≥0 → (Unit ⊕ BrownianEqualBlockCoordinate n) → ℝ) (hV : Continuous V)
    (hphys : ∀ s, V s (Sum.inl ()) = (s : ℝ)) (T : ℝ≥0) (hT : 2 * ε < D - (T : ℝ)) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inl ()) (V r.toNNReal)) +
      (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr i) (Sum.inr i) (V r.toNNReal)) = 0 := by
  let F := brownianEqualBlockItoTest ε D xp yp
  have hF : ContDiff ℝ 2 F := (contDiff_brownianEqualBlockItoTest hε D xp yp).of_le (by norm_num)
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let A : ℝ → ℝ := fun r => vectorPartial F (Sum.inl ()) (V r.toNNReal)
  let Q : BrownianEqualBlockCoordinate n → ℝ → ℝ := fun i r => vectorSecondPartial F (Sum.inr i) (Sum.inr i) (V r.toNNReal)
  have hA : Integrable A μ :=
    ((((vectorPartial_continuous F hF (Sum.inl ())).comp hV).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hQ (i) : Integrable (Q i) μ :=
    ((((vectorSecondPartial_continuous F hF (Sum.inr i) (Sum.inr i)).comp hV).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hQs := integrable_finsetSum Finset.univ (fun i _ => hQ i)
  have hint : (∫ r, A r + (1 / 2 : ℝ) * ∑ i, Q i r ∂μ) =
      (∫ r, A r ∂μ) + (1 / 2 : ℝ) * ∑ i, ∫ r, Q i r ∂μ := by
    rw [integral_add hA (hQs.const_mul (1 / 2 : ℝ)), integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => hQ i)]
  have hz : (∫ r, A r + (1 / 2 : ℝ) * ∑ i, Q i r ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hband : 2 * ε < D - V r.toNNReal (Sum.inl ()) := by
      rw [hphys]
      have hcoe : (r.toNNReal : ℝ) ≤ T := by exact_mod_cast hrT
      linarith
    have hg := brownianEqualBlockItoTest_generator_zero hε D xp yp (V r.toNNReal) hband
    simpa only [timeSpaceGenerator, mul_zero, Finset.sum_const_zero, add_zero, one_pow, mul_one, Pi.zero_apply, F, A, Q] using hg
  rw [hint] at hz
  exact hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual backward equal Brownian block representation before the positive
working-band terminal. Every local coordinate integral retains its full
canonical clipped true-L² martingale characterization. All differential and
regulator cancellation premises are discharged from the actual kernel. -/
theorem brownianEqualBlock_backward_canonicalLocal {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianEqualBlockCoordinate n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (W : ℝ≥0 → Ω → BrownianEqualBlockCoordinate n → ℝ) (hWa : StronglyAdapted ℱ W)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (kL kU : BrownianEqualBlockCoordinate n → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hWI : ∀ i T,
      (fun ω => W T ω i - W 0 ω i - (kL i ω T - kU i ω T)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
          (fun _ => stronglyMeasurable_const) (Filter.Eventually.of_forall (fun _ => continuous_const)) T)
    (hcontactL : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hcontactU : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hbottomL : ∀ j : Fin n, ∀ᵐ ω ∂P, (kL (Sum.inr j) ω).measure = 0)
    (hbottomU : ∀ j : Fin n, ∀ᵐ ω ∂P, (kU (Sum.inr j) ω).measure = 0)
    {ε : ℝ} (hε : 0 < ε) (D : ℝ) (xp : Fin n → ℝ) (yp : Fin n → ℝ) :
    ∃ J : BrownianEqualBlockCoordinate n → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (J i) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J i t ω)) ∧
        ∃ G : ℕ → ℝ≥0 → Ω → ℝ,
          (∀ k, StronglyAdapted ℱ (G k) ∧ Martingale (G k) ℱ P ∧
            (∀ᵐ ω ∂P, Continuous (fun t => G k t ω)) ∧ (∀ t, MemLp (G k t) 2 P) ∧
              ∀ T, ∃ H : predictableL2Closure ℱ P,
                (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                  horizonIntegrand (fun t ω => realAmplitudeClip k
                    (vectorPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr i) (timeSpaceState W t ω))) T ∧
                    G k T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
          ∀ᵐ ω ∂P, ∀ T (k : ℕ),
            (∀ s ≤ T, ‖vectorPartial (brownianEqualBlockItoTest ε D xp yp) (Sum.inr i) (timeSpaceState W s ω)‖ ≤ (k : ℝ)) →
              ∀ t ≤ T, J i t ω = G k t ω) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, 2 * ε < D - (T : ℝ) →
        brownianEqualBlockHeat (D - (T : ℝ)) (fun i => W T ω (Sum.inl i)) xp (fun j => W T ω (Sum.inr j)) yp -
          brownianEqualBlockHeat D (fun i => W 0 ω (Sum.inl i)) xp (fun j => W 0 ω (Sum.inr j)) yp =
            ∑ i, J i T ω := by
  classical
  let F := brownianEqualBlockItoTest ε D xp yp
  have hF : ContDiff ℝ 2 F := (contDiff_brownianEqualBlockItoTest hε D xp yp).of_le (by norm_num)
  obtain ⟨J, hJ, hformula⟩ := timeDependent_ito_C2_finiteVariation_continuous
    B hB ℱ hBa hind hcross hjoint W (fun _ _ _ => 0) (fun _ _ _ => 1) hWa hWc
    (fun _ => Filter.Eventually.of_forall (fun _ _ _ => by simp))
    (fun _ _ => stronglyMeasurable_const)
    (fun _ => Filter.Eventually.of_forall (fun _ => continuous_const))
    kL kU hkL hkU hkL0 hkU0 hRa
    (fun i T => by simpa only [integral_zero, sub_zero] using hWI i T) F hF
  refine ⟨J, ?_, ?_⟩
  · simpa only [F, mul_one] using hJ
  · filter_upwards [hformula, hWc, ae_all_iff.mpr hcontactL, ae_all_iff.mpr hcontactU,
      ae_all_iff.mpr hbottomL, ae_all_iff.mpr hbottomU]
      with ω hI hW hcL hcU hbL hbU
    intro T hT
    have hL (i : BrownianEqualBlockCoordinate n) :
        (∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (timeSpaceState W t ω) ∂(kL i ω).measure) = 0 := by
      cases i with
      | inl i =>
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_of_ae (hcL i)] with t ht
        obtain ⟨j, hj⟩ := ht
        exact brownianEqualBlockItoTest_neumann hε D xp yp (timeSpaceState W t ω) i j hj
      | inr j => rw [hbL j]; simp
    have hU (i : BrownianEqualBlockCoordinate n) :
        (∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (timeSpaceState W t ω) ∂(kU i ω).measure) = 0 := by
      cases i with
      | inl i =>
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_of_ae (hcU i)] with t ht
        obtain ⟨j, hj⟩ := ht
        exact brownianEqualBlockItoTest_neumann hε D xp yp (timeSpaceState W t ω) i j hj
      | inr j => rw [hbU j]; simp
    have hIto := hI T
    simp only [mul_zero, integral_zero, Finset.sum_const_zero, add_zero, hL, hU,
      sub_self, one_pow, mul_one] at hIto
    have hdt := brownianEqualBlockItoTest_prefix_drift_zero hε D xp yp
      (fun t => timeSpaceState W t ω) (timeSpaceState_continuous W ω hW)
      (fun _ => rfl) T hT
    have hbase : F (timeSpaceState W T ω) - F (timeSpaceState W 0 ω) = ∑ i, J i T ω := by
      dsimp only [F] at hIto ⊢
      linarith
    have hD : 2 * ε ≤ D := by
      have hT0 := T.coe_nonneg
      linarith
    have hvalueT : F (timeSpaceState W T ω) =
        brownianEqualBlockHeat (D - (T : ℝ)) (fun i => W T ω (Sum.inl i)) xp (fun j => W T ω (Sum.inr j)) yp := by
      change brownianEqualBlockHeatExtension ε (D - (T : ℝ)) _ xp _ yp = _
      exact brownianEqualBlockHeatExtension_eq hε hT.le _ xp _ yp
    have hvalue0 : F (timeSpaceState W 0 ω) =
        brownianEqualBlockHeat D (fun i => W 0 ω (Sum.inl i)) xp (fun j => W 0 ω (Sum.inr j)) yp := by
      change brownianEqualBlockHeatExtension ε (D - (0 : ℝ≥0)) _ xp _ yp = _
      simpa only [NNReal.coe_zero, sub_zero, timeSpaceState_space] using brownianEqualBlockHeatExtension_eq hε hD
        (fun i => W 0 ω (Sum.inl i)) xp (fun j => W 0 ω (Sum.inr j)) yp
    rw [hvalueT, hvalue0] at hbase
    exact hbase


end InterlacingDiffusions.Stochastic
