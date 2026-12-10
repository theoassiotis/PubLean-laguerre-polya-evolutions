module

public import OrbitalBeta.Boundary.PositiveSpikeCoherence
public import OrbitalBeta.Foundations.DirichletDuality
public import OrbitalBeta.Foundations.PositiveSpikePrefixLimit
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! Conditional finite prefixes of the actual independent-Gamma spike process.
The Gamma radius is integrated out before disintegration, so zero scale needs
no inverse amplitude or full-support argument. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators NNReal
namespace OrbitalBeta
open Draft Foundations

/-- Joint measurability in the scale and all finite Gamma coordinates. -/
theorem measurable_positiveSpikeFinitePrefix_scale (c : ℝ) :
    ∀ N, Measurable (fun p : ℝ≥0 × (Fin N → ℝ) => positiveSpikeFinitePrefix p.1 c N p.2) := by
  intro N
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
      change Measurable (fun p : ℝ≥0 × (Fin (N+1) → ℝ) =>
        (positiveSpikeFinitePrefix p.1 c N (fun i => p.2 i.castSucc),
          positiveSpikeRow N c (Real.toNNReal ((p.1 : ℝ) * ∑ i, p.2 i))))
      exact (ih.comp (measurable_fst.prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd))).prodMk
        ((continuous_positiveSpikeRow N c).measurable.comp
          (measurable_fst.coe_nnreal_real.mul
            (Finset.measurable_fun_sum _ fun i _ =>
              (measurable_pi_apply i).comp measurable_snd)).real_toNNReal)

/-- Only the scaled increments determine a finite spike prefix. -/
theorem positiveSpikeFinitePrefix_eq_of_scaled (c : ℝ) :
    ∀ (N : ℕ) (s r : ℝ≥0) (g h : Fin N → ℝ),
      (∀ i, (s : ℝ) * g i = (r : ℝ) * h i) →
        positiveSpikeFinitePrefix s c N g = positiveSpikeFinitePrefix r c N h := by
  intro N
  induction N with
  | zero => intros; rfl
  | succ N ih =>
      intro s r g h heq
      apply Prod.ext
      · exact ih s r (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => heq i.castSucc)
      · change positiveSpikeRow N c _ = positiveSpikeRow N c _
        apply congrArg (positiveSpikeRow N c)
        apply congrArg Real.toNNReal
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => heq i)

/-- The normalized Gamma bridge indexed by the actual top row. -/
def positiveSpikeConditionalPrefixKernel (t : PositiveTheta) (c : ℝ) (N : ℕ) :
    Kernel (Row (N+1)) (OrbitalPrefix (N+1)) :=
  samplingKernel (dirichletWeights (N+1) t).toProbabilityMeasure
    (fun p => positiveSpikeFinitePrefix (Real.toNNReal (p.1.val 0-c)) c (N+1) p.2)
    ((measurable_positiveSpikeFinitePrefix_scale c (N+1)).comp
      (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_fst)).sub
        measurable_const |>.real_toNNReal |>.prodMk measurable_snd))

instance positiveSpikeConditionalPrefixKernel_isMarkov (t : PositiveTheta) (c : ℝ) (N : ℕ) :
    IsMarkovKernel (positiveSpikeConditionalPrefixKernel t c N) := by
  unfold positiveSpikeConditionalPrefixKernel
  infer_instance

theorem positiveSpikeConditionalPrefixKernel_apply (t : PositiveTheta) (c : ℝ) (N : ℕ)
    (b : Row (N+1)) :
    positiveSpikeConditionalPrefixKernel t c N b =
      (dirichletWeights (N+1) t).map
        (positiveSpikeFinitePrefix (Real.toNNReal (b.val 0-c)) c (N+1)) := rfl

/-- Sampling a fixed noise independently gives the associated joint kernel law. -/
theorem map_prod_samplingKernel {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Y] (ν : Measure X) [IsFiniteMeasure ν] (noise : ProbabilityMeasure W)
    (f : X × W → Y) (hf : Measurable f) :
    (ν.prod (noise : Measure W)).map (fun p => (p.1, f p)) =
      ν ⊗ₘ samplingKernel noise f hf := by
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply (measurable_fst.prodMk hf) (hA.prod hB),
    Measure.prod_apply ((measurable_fst.prodMk hf) (hA.prod hB)),
    Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · have hfx : Measurable (fun w : W => f (x,w)) := hf.comp measurable_prodMk_left
    rw [indicator_of_mem hx, samplingKernel_apply, Measure.map_apply hfx hB]
    congr 1
    ext w
    simp [hx]
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' ((fun p : X × W => (p.1, f p)) ⁻¹' (A ×ˢ B)) = ∅ := by
      ext w
      simp [hx]
    rw [he, measure_empty]



theorem coherent_joint_top_prefix (K : Links) [∀ n, IsMarkovKernel (K n)]
    (M : Draft.Law) (hM : Coherent K M) (N : ℕ) :
    (M : Measure Draft.Array).map (fun a => (a N, arrayPrefix N a)) =
      ((M : Measure Draft.Array).map (fun a => a N)) ⊗ₘ finiteOrbital K N := by
  apply Measure.ext_prod
  intro A B hA hB
  let E : Set Draft.Array := (fun a => a N) ⁻¹' A
  have hE : @MeasurableSet Draft.Array (tailSigma N) E :=
    (measurable_row_tail N N le_rfl) hA
  have h := congrArg (fun ρ : Measure (OrbitalPrefix (N+1)) => ρ B)
    (coherent_finiteOrbital_restrict K M hM N E hE)
  rw [Measure.map_apply (measurable_arrayPrefix N) hB,
    Measure.restrict_apply ((measurable_arrayPrefix N) hB),
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply N)] at h
  rw [Measure.map_apply ((measurable_pi_apply N).prodMk (measurable_arrayPrefix N)) (hA.prod hB),
    Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (Kernel.measurable_coe _ hB) (measurable_pi_apply N)]
  convert h using 1
  congr 1
  ext a
  simp only [E, mem_preimage, mem_prod, mem_inter_iff]
  tauto

/-- Radius/normalized-weight independence gives the explicit bridge
disintegration of the independent-Gamma process, without coherence as input. -/
theorem positiveSpikeProcess_joint_top_prefix_bridge
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) (N : ℕ) :
    (positiveSpikeProcess t scale c : Measure Draft.Array).map
        (fun a => (a N, arrayPrefix N a)) =
      (positiveSpikeGammaRowLaw t c scale N : Measure (Row (N+1))) ⊗ₘ
        positiveSpikeConditionalPrefixKernel t c N := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  let μ := Measure.pi (fun _ : Fin (N+1) => gammaMeasure t.val 1)
  let R := gammaMeasure (((N+1 : ℕ) : ℝ) * t.val) 1
  let : IsProbabilityMeasure R :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) t.property) zero_lt_one
  let D := dirichletWeights (N+1) t
  let b : ℝ → Row (N+1) := fun r => positiveSpikeRow N c (Real.toNNReal ((scale : ℝ)*r))
  have hb : Measurable b := (continuous_positiveSpikeRow N c).measurable.comp
    (measurable_const.mul measurable_id).real_toNNReal
  let F : (Fin (N+1) → ℝ) × ℝ → Row (N+1) × OrbitalPrefix (N+1) :=
    fun p => (b p.2, positiveSpikeFinitePrefix (Real.toNNReal ((scale : ℝ)*p.2)) c (N+1) p.1)
  have hF : Measurable F := (hb.comp measurable_snd).prodMk
    ((measurable_positiveSpikeFinitePrefix_scale c (N+1)).comp
      ((measurable_const.mul measurable_snd).real_toNNReal.prodMk measurable_fst))
  have hrad : μ.map (fun g => (normalizedWeights g, ∑ i, g i)) = D.prod R := by
    simpa only [μ, D, R, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      dirichletWeights_eq_map_normalizedWeights] using
      gammaPi_map_normalizedWeights_sum (Nat.succ_pos N)
        (fun _ : Fin (N+1) => t.val) (fun _ => t.property)
  have hfinite : μ.map (fun g => (b (∑ i, g i), positiveSpikeFinitePrefix scale c (N+1) g)) =
      (D.prod R).map F := by
    rw [← hrad, Measure.map_map hF
      ((measurable_normalizedWeights (N+1)).prodMk (by fun_prop))]
    apply Measure.map_congr
    filter_upwards [independentGamma_ae_pos (N+1) t] with g hg
    have hsum : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hg i) Finset.univ_nonempty
    apply Prod.ext
    · rfl
    · apply positiveSpikeFinitePrefix_eq_of_scaled
      intro i
      change (scale : ℝ)*g i =
        (Real.toNNReal ((scale : ℝ)*(∑ j, g j)) : ℝ)*normalizedWeights g i
      simp only [Real.coe_toNNReal']
      rw [max_eq_left (by exact mul_nonneg scale.property hsum.le)]
      change (scale : ℝ)*g i = ((scale : ℝ)*(∑ j, g j))*(g i/(∑ j, g j))
      field_simp [hsum.ne']
  let G : Row (N+1) × (Fin (N+1) → ℝ) → Row (N+1) × OrbitalPrefix (N+1) :=
    fun p => (p.1, positiveSpikeFinitePrefix (Real.toNNReal (p.1.val 0-c)) c (N+1) p.2)
  have hG : Measurable G := measurable_fst.prodMk
    ((measurable_positiveSpikeFinitePrefix_scale c (N+1)).comp
      ((((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_fst)).sub
        measurable_const).real_toNNReal.prodMk measurable_snd))
  have hprod : (D.prod R).map F = (R.map b) ⊗ₘ positiveSpikeConditionalPrefixKernel t c N := by
    calc
      _ = ((D.prod R).map Prod.swap).map (G ∘ Prod.map b id) := by
        rw [Measure.map_map (hG.comp (hb.prodMap measurable_id)) measurable_swap]
        congr 1
        funext p
        apply Prod.ext
        · rfl
        · change positiveSpikeFinitePrefix (Real.toNNReal ((scale : ℝ)*p.2)) c (N+1) p.1 =
            positiveSpikeFinitePrefix (Real.toNNReal ((b p.2).val 0-c)) c (N+1) p.1
          simp only [b, positiveSpikeRow_zero, add_sub_cancel_left, Real.toNNReal_coe]
      _ = (R.prod D).map (G ∘ Prod.map b id) := by rw [Measure.prod_swap]
      _ = ((R.map b).prod D).map G := by
        rw [← Measure.map_map hG (hb.prodMap measurable_id),
          ← Measure.map_prod_map R D hb measurable_id, Measure.map_id]
      _ = _ := map_prod_samplingKernel (R.map b) D.toProbabilityMeasure _ _
  have hpack : Measurable (fun p : OrbitalPrefix (N+1) => (p.2,p)) :=
    measurable_snd.prodMk measurable_id
  calc
    _ = ((positiveSpikeProcess t scale c : Measure Draft.Array).map (arrayPrefix N)).map
        (fun p => (p.2,p)) := by
      rw [Measure.map_map hpack (measurable_arrayPrefix N)]
      apply Measure.map_congr
      exact ae_of_all _ fun a => Prod.ext (arrayPrefix_top N a).symm rfl
    _ = μ.map (fun g => (b (∑ i, g i), positiveSpikeFinitePrefix scale c (N+1) g)) := by
      rw [positiveSpikeProcess_prefix,
        Measure.map_map hpack
          (measurable_positiveSpikeFinitePrefix scale c (N+1))]
      rfl
    _ = _ := hfinite
    _ = _ := hprod
    _ = _ := by rw [positiveSpikeGammaRowLaw_coe]

/-- The finite normalized-weight prefix is the common infinite-Gamma ratio
sampler used in the weak-limit theorem. This is an algebraic identity for all inputs. -/
theorem positiveSpikeFinitePrefix_normalized_eq_sample
    (N : ℕ) (c : ℝ) (s : ℝ≥0) (g : ℕ → ℝ) :
    positiveSpikeFinitePrefix s c (N+1)
        (fun i => g i / (∑ j : Fin (N+1), g j)) =
      positiveSpikePrefixSample N N c s g := by
  let h : ℕ → ℝ := fun i => g i / (∑ j : Fin (N+1), g j)
  change positiveSpikeFinitePrefix s c (N+1) (fun i => h i) = _
  rw [positiveSpikeFinitePrefix_restrict s c h (N+1)]
  rw [show (arrayRowsPrefix (N+1)) = arrayPrefix N from funext (arrayRowsPrefix_succ_eq N)]
  apply (orbitalPrefixEquivRows (N+1)).injective
  funext i
  change prefixRows (N+1) (arrayPrefix N (positiveSpikeArray s c h)) i =
    prefixRows (N+1) (positiveSpikePrefixSample N N c s g) i
  rw [arrayPrefix_row]
  simp only [positiveSpikePrefixSample, prefixRows_rowsPrefix]
  change positiveSpikeRow i.val c _ = positiveSpikeRow i.val c _
  apply congrArg (positiveSpikeRow i.val c)
  apply congrArg Real.toNNReal
  change (s : ℝ) * (∑ j : Fin (i.val+1), g j / (∑ k : Fin (N+1), g k)) = _
  rw [← Finset.sum_div]
  ring

/-- Exact identification of the full bridge law with the common ratio sampler. -/
theorem positiveSpikePrefixSamplerLaw_self_eq_dirichlet
    (t : PositiveTheta) (N : ℕ) (c : ℝ) (s : ℝ≥0) :
    (positiveSpikePrefixSamplerLaw t N N c s : Measure (OrbitalPrefix (N+1))) =
      (dirichletWeights (N+1) t).map (positiveSpikeFinitePrefix s c (N+1)) := by
  change (positiveSpikeInput t).map (positiveSpikePrefixSample N N c s) = _
  rw [dirichletWeights_eq_map_normalizedWeights,
    Measure.map_map (measurable_positiveSpikeFinitePrefix s c (N+1))
      (measurable_normalizedWeights (N+1)),
    ← positiveSpikeInput_map_fin t (N+1),
    Measure.map_map ((measurable_positiveSpikeFinitePrefix s c (N+1)).comp
      (measurable_normalizedWeights (N+1)))
      (Measurable.of_eval fun i => measurable_pi_apply i.val)]
  congr 1
  funext g
  exact (positiveSpikeFinitePrefix_normalized_eq_sample N c s g).symm

/-- Projection of a full bridge gives the corresponding fixed lower-prefix sampler. -/
theorem map_positiveSpikeConditionalPrefixKernel
    (t : PositiveTheta) (c : ℝ) (k N : ℕ) (hkN : k ≤ N) (b : Row (N+1)) :
    Measure.map (prefixProjection k N hkN) (positiveSpikeConditionalPrefixKernel t c N b) =
      (positiveSpikePrefixSamplerLaw t k N c (Real.toNNReal (b.val 0-c)) :
        Measure (OrbitalPrefix (k+1))) := by
  rw [positiveSpikeConditionalPrefixKernel_apply,
    ← positiveSpikePrefixSamplerLaw_self_eq_dirichlet]
  change Measure.map (prefixProjection k N hkN)
      ((positiveSpikeInput t).map (positiveSpikePrefixSample N N c (Real.toNNReal (b.val 0-c)))) = _
  rw [Measure.map_map (measurable_prefixProjection k N hkN)
    (measurable_positiveSpikePrefixSample N N c _)]
  congr 1
  funext g
  exact prefixProjection_positiveSpikePrefixSample k N N hkN c _ g

/-- Comparison of the two genuine disintegrations gives the actual orbital
kernel identity on almost every process row. Coherence is supplied explicitly
here and is discharged by the actual process-coherence theorem in applications. -/
theorem positiveSpikeProcess_finiteOrbital_eq_bridge_ae_of_coherent
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ)
    (hcoh : Coherent (dixonAnderson (.finite t)) (positiveSpikeProcess t scale c)) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array), ∀ N,
      finiteOrbital (dixonAnderson (.finite t)) N (a N) =
        positiveSpikeConditionalPrefixKernel t c N (a N) := by
  apply ae_all_iff.mpr
  intro N
  have heq :
      finiteOrbital (dixonAnderson (.finite t)) N =ᵐ[
        (positiveSpikeProcess t scale c : Measure Draft.Array).map (fun a => a N)]
        positiveSpikeConditionalPrefixKernel t c N := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [← coherent_joint_top_prefix _ _ hcoh N,
      positiveSpikeProcess_joint_top_prefix_bridge, positiveSpikeProcess_row]
  exact ae_of_ae_map (measurable_pi_apply N).aemeasurable heq

/-- The projected actual orbital kernels agree with the common normalized
Gamma sampler, almost surely simultaneously at every pair of finite ranks. -/
theorem positiveSpikeProcess_finiteOrbitalProjection_eq_sampler_ae_of_coherent
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ)
    (hcoh : Coherent (dixonAnderson (.finite t)) (positiveSpikeProcess t scale c)) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array), ∀ N k (hkN : k ≤ N),
      finiteOrbitalProjection (dixonAnderson (.finite t)) k N hkN (a N) =
        (positiveSpikePrefixSamplerLaw t k N c (Real.toNNReal ((a N).val 0-c)) :
          Measure (OrbitalPrefix (k+1))) := by
  filter_upwards [positiveSpikeProcess_finiteOrbital_eq_bridge_ae_of_coherent t scale c hcoh]
    with a ha
  intro N k hkN
  rw [finiteOrbitalProjection, Kernel.map_apply _ (measurable_prefixProjection k N hkN),
    ha N, map_positiveSpikeConditionalPrefixKernel]

/-- The always-valid `k+n` indexing used by actual orbital probability laws. -/
theorem positiveSpikeProcess_orbitalPrefixLaw_eq_sampler_ae_of_coherent
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ)
    (hcoh : Coherent (dixonAnderson (.finite t)) (positiveSpikeProcess t scale c)) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array), ∀ k n,
      orbitalPrefixLaw (.finite t) k n a =
        positiveSpikePrefixSamplerLaw t k (k+n) c (Real.toNNReal ((a (k+n)).val 0-c)) := by
  filter_upwards [positiveSpikeProcess_finiteOrbitalProjection_eq_sampler_ae_of_coherent
    t scale c hcoh] with a ha
  intro k n
  apply ProbabilityMeasure.toMeasure_injective
  exact ha (k+n) k (Nat.le_add_right k n)

/-- Actual unconditional full-prefix kernel identification for the coherent
independent-Gamma spike process. -/
theorem positiveSpikeProcess_finiteOrbital_eq_bridge_ae
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array), ∀ N,
      finiteOrbital (dixonAnderson (.finite t)) N (a N) =
        positiveSpikeConditionalPrefixKernel t c N (a N) :=
  positiveSpikeProcess_finiteOrbital_eq_bridge_ae_of_coherent t scale c
    (positiveSpikeProcess_coherent t scale c)

/-- Actual unconditional projected-kernel identification at all finite ranks. -/
theorem positiveSpikeProcess_finiteOrbitalProjection_eq_sampler_ae
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array), ∀ N k (hkN : k ≤ N),
      finiteOrbitalProjection (dixonAnderson (.finite t)) k N hkN (a N) =
        (positiveSpikePrefixSamplerLaw t k N c (Real.toNNReal ((a N).val 0-c)) :
          Measure (OrbitalPrefix (k+1))) :=
  positiveSpikeProcess_finiteOrbitalProjection_eq_sampler_ae_of_coherent t scale c
    (positiveSpikeProcess_coherent t scale c)

/-- Actual orbital probability laws coincide almost surely with the common
ratio samplers, simultaneously for every lower rank and top-row offset. -/
theorem positiveSpikeProcess_orbitalPrefixLaw_eq_sampler_ae
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array), ∀ k n,
      orbitalPrefixLaw (.finite t) k n a =
        positiveSpikePrefixSamplerLaw t k (k+n) c (Real.toNNReal ((a (k+n)).val 0-c)) :=
  positiveSpikeProcess_orbitalPrefixLaw_eq_sampler_ae_of_coherent t scale c
    (positiveSpikeProcess_coherent t scale c)

end OrbitalBeta
