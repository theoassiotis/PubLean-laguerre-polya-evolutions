module

public import GLNSpde.Finite.LogDoobCanonicalDriver

/-! The canonical logarithmic residual of a Borel drift on a full-measure set
of continuous drift paths. The deterministic-time spectral equalities supply
the Brownian family on the trace of the canonical path filtration. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped BigOperators NNReal

namespace LaguerrePolyaEvolutions

variable {n : ℕ}

/-- Ambient canonical residual, with a primitive defined on every row path. -/
def canonicalLogRowResidual (b : (Fin n → ℝ) → Fin n → ℝ)
    (t : Time) (p : LogRowPath n) (i : Fin n) : ℝ :=
  p t i - p 0 i - adaptedTimePrimitive (fun r (q : LogRowPath n) => b (q r) i) t p

theorem canonicalLogRowResidual_adapted {b : (Fin n → ℝ) → Fin n → ℝ} (hb : Measurable b) :
    StronglyAdapted (logRowPathNaturalFiltration n) (canonicalLogRowResidual b) := by
  intro t
  let F := logRowPathNaturalFiltration n
  have hd (i : Fin n) : StronglyAdapted F (fun r (p : LogRowPath n) => b (p r) i) := fun r =>
    ((measurable_pi_apply i).comp (hb.comp (logRowPathNaturalFiltration_adapted r).measurable)).stronglyMeasurable
  have hi (i : Fin n) : StronglyMeasurable[F t] (fun p => canonicalLogRowResidual b t p i) :=
    (((continuous_apply i).comp_stronglyMeasurable (logRowPathNaturalFiltration_adapted t)).sub
      ((continuous_apply i).comp_stronglyMeasurable
        ((logRowPathNaturalFiltration_adapted 0).mono (F.mono bot_le)))).sub
      (adaptedTimePrimitive_stronglyAdapted F _ (hd i) t)
  let : MeasurableSpace (LogRowPath n) := F t
  exact (Measurable.of_eval fun i => (hi i).measurable).stronglyMeasurable

@[simp] theorem canonicalLogRowResidual_zero (b : (Fin n → ℝ) → Fin n → ℝ) (p : LogRowPath n) :
    canonicalLogRowResidual b 0 p = 0 := by
  funext i
  simp [canonicalLogRowResidual, adaptedTimePrimitive_zero]

/-- On a path with continuous drift, the ambient primitive is the ordinary
deterministic time integral. -/
theorem canonicalLogRowResidual_equation (b : (Fin n → ℝ) → Fin n → ℝ) (p : LogRowPath n)
    (hp : Continuous (fun r : Time => b (p r))) (i : Fin n) (t : Time) :
    p t i - p 0 i - timeIntegral (fun r => b (p r) i) t = canonicalLogRowResidual b t p i := by
  unfold canonicalLogRowResidual
  rw [adaptedTimePrimitive_eq_integral _ p ((continuous_apply i).comp hp), timeIntegral,
    intervalIntegral.integral_of_le t.coe_nonneg]

theorem canonicalLogRowResidual_continuous (b : (Fin n → ℝ) → Fin n → ℝ) (p : LogRowPath n)
    (hp : Continuous (fun r : Time => b (p r))) :
    Continuous (fun t => canonicalLogRowResidual b t p) := by
  apply continuous_pi
  intro i
  have hprim : Continuous (fun t => timeIntegral (fun r => b (p r) i) t) := by
    let k : ℝ → ℝ := fun r => b (p r.toNNReal) i
    have hk : Continuous k := ((continuous_apply i).comp hp).comp continuous_real_toNNReal
    exact (intervalIntegral.continuous_primitive (fun s t => hk.intervalIntegrable s t) 0).comp
      NNReal.continuous_coe
  simp_rw [← canonicalLogRowResidual_equation b p hp i]
  exact (((continuous_apply i).comp p.continuous).sub continuous_const).sub hprim

/-- The real projected spectral test for the standard Brownian clock. -/
def canonicalLogRowSpectralTest (b : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) (g : ℝ → ℝ)
    (t : Time) (p : LogRowPath n) : ℝ :=
  Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2) * g (∑ i, ξ i * canonicalLogRowResidual b t p i)

theorem canonicalLogRowSpectralTest_adapted {b : (Fin n → ℝ) → Fin n → ℝ} (hb : Measurable b)
    (ξ : Fin n → ℝ) {g : ℝ → ℝ} (hg : Measurable g) (t : Time) :
    Measurable[logRowPathNaturalFiltration n t] (canonicalLogRowSpectralTest b ξ g t) :=
  measurable_const.mul (hg.comp (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.mul ((measurable_pi_apply i).comp (canonicalLogRowResidual_adapted hb t).measurable)))

/-- The exact deterministic-time trigonometric identities on the original
log-row path law and its canonical past events. -/
def CanonicalLogRowSpectralIdentities (μ : Measure (LogRowPath n))
    (b : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (ξ : Fin n → ℝ) (g : ℝ → ℝ), (g = Real.cos ∨ g = Real.sin) →
    ∀ s t : Time, s ≤ t → ∀ A : Set (LogRowPath n),
      MeasurableSet[logRowPathNaturalFiltration n s] A →
      (∫ p in A, canonicalLogRowSpectralTest b ξ g s p ∂μ) =
        ∫ p in A, canonicalLogRowSpectralTest b ξ g t p ∂μ

/-- The subspace law retaining the whole original path on the full-measure set. -/
def canonicalLogRowTraceMeasure (μ : Measure (LogRowPath n)) (S : Set (LogRowPath n)) : Measure S :=
  μ.comap Subtype.val

def canonicalLogRowTraceFiltration (S : Set (LogRowPath n)) :
    Filtration Time (inferInstance : MeasurableSpace S) :=
  traceFiltration (logRowPathNaturalFiltration n) S

theorem canonicalLogRowTraceMeasure_preserving (μ : Measure (LogRowPath n))
    {S : Set (LogRowPath n)} (hS : MeasurableSet S) (hfull : ∀ᵐ p ∂μ, p ∈ S) :
    MeasurePreserving (Subtype.val : S → LogRowPath n) (canonicalLogRowTraceMeasure μ S) μ :=
  fullMeasureTrace_inclusion μ S hS hfull

theorem canonicalLogRowTraceMeasure_probability (μ : Measure (LogRowPath n)) [IsProbabilityMeasure μ]
    {S : Set (LogRowPath n)} (hS : MeasurableSet S) (hfull : ∀ᵐ p ∂μ, p ∈ S) :
    IsProbabilityMeasure (canonicalLogRowTraceMeasure μ S) :=
  (canonicalLogRowTraceMeasure_preserving μ hS hfull).hasLaw.isProbabilityMeasure

theorem canonicalLogRowTraceMeasure_map (μ : Measure (LogRowPath n))
    {S : Set (LogRowPath n)} (hS : MeasurableSet S) (hfull : ∀ᵐ p ∂μ, p ∈ S) :
    (canonicalLogRowTraceMeasure μ S).map (Subtype.val : S → LogRowPath n) = μ :=
  (canonicalLogRowTraceMeasure_preserving μ hS hfull).map_eq

theorem canonicalLogRowTraceEval_adapted (S : Set (LogRowPath n)) :
    StronglyAdapted (canonicalLogRowTraceFiltration S) (fun t (p : S) => p.val t) := fun t =>
  (logRowPathNaturalFiltration_adapted t).comp_measurable
    (comap_measurable (Subtype.val : S → LogRowPath n))

private theorem trace_spectral_setIntegral {μ : Measure (LogRowPath n)}
    {S : Set (LogRowPath n)} (hS : MeasurableSet S) (hfull : ∀ᵐ p ∂μ, p ∈ S)
    {b : (Fin n → ℝ) → Fin n → ℝ} (hb : Measurable b) (hTest : CanonicalLogRowSpectralIdentities μ b)
    (ξ : Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g) (htrig : g = Real.cos ∨ g = Real.sin)
    {s t : Time} (hst : s ≤ t) {A : Set S} (hA : MeasurableSet[canonicalLogRowTraceFiltration S s] A) :
    (∫ p in A, canonicalLogRowSpectralTest b ξ g s p.val ∂canonicalLogRowTraceMeasure μ S) =
      ∫ p in A, canonicalLogRowSpectralTest b ξ g t p.val ∂canonicalLogRowTraceMeasure μ S := by
  rcases hA with ⟨A₀, hA₀, rfl⟩
  have hA₀m : MeasurableSet A₀ := (logRowPathNaturalFiltration n).le s _ hA₀
  have hMeas (u : Time) : AEStronglyMeasurable (canonicalLogRowSpectralTest b ξ g u) μ :=
    ((canonicalLogRowSpectralTest_adapted hb ξ hg u).mono
      ((logRowPathNaturalFiltration n).le u) le_rfl).aestronglyMeasurable
  have hmap := canonicalLogRowTraceMeasure_map μ hS hfull
  have hTransfer (u : Time) := setIntegral_map (f := canonicalLogRowSpectralTest b ξ g u)
    (g := (Subtype.val : S → LogRowPath n)) hA₀m
    (by rw [hmap]; exact hMeas u) measurable_subtype_coe.aemeasurable
  simp only [hmap] at hTransfer
  exact (hTransfer s).symm.trans ((hTest ξ g htrig s t hst A₀ hA₀).trans (hTransfer t))

private theorem trace_spectral_martingale {μ : Measure (LogRowPath n)} [IsProbabilityMeasure μ]
    {S : Set (LogRowPath n)} (hS : MeasurableSet S) (hfull : ∀ᵐ p ∂μ, p ∈ S)
    {b : (Fin n → ℝ) → Fin n → ℝ} (hb : Measurable b) (hTest : CanonicalLogRowSpectralIdentities μ b)
    (ξ : Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hgb : ∀ q, ‖g q‖ ≤ 1)
    (htrig : g = Real.cos ∨ g = Real.sin) :
    Martingale (fun t (p : S) => canonicalLogRowSpectralTest b ξ g t p.val)
      (canonicalLogRowTraceFiltration S) (canonicalLogRowTraceMeasure μ S) := by
  let F := canonicalLogRowTraceFiltration S
  let P := canonicalLogRowTraceMeasure μ S
  let M : Process S ℝ := fun t p => canonicalLogRowSpectralTest b ξ g t p.val
  let : IsProbabilityMeasure P := canonicalLogRowTraceMeasure_probability μ hS hfull
  have hMa : StronglyAdapted F M := fun t =>
    (canonicalLogRowSpectralTest_adapted hb ξ hg t).stronglyMeasurable.comp_measurable
      (comap_measurable (Subtype.val : S → LogRowPath n))
  have hMi (t : Time) : Integrable (M t) P := by
    apply (integrable_const (Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2))).mono'
      ((hMa t).mono (F.le t)).aestronglyMeasurable
    apply ae_of_all
    intro p
    change ‖Real.exp _ * g _‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hgb _) (Real.exp_pos _).le).trans_eq (mul_one _)
  refine ⟨hMa, ?_⟩
  intro s t hst
  apply (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hMi t)
    (fun _ _ _ => (hMi s).integrableOn) _ (hMa s).aestronglyMeasurable).symm
  intro A hA _
  exact trace_spectral_setIntegral hS hfull hb hTest ξ g hg htrig hst hA

/-- Continuous coordinate drivers obtained from the canonical residual on the
set where the pathwise drift is continuous. -/
def canonicalLogRowDriver (b : (Fin n → ℝ) → Fin n → ℝ) {S : Set (LogRowPath n)}
    (hc : ∀ p ∈ S, Continuous (fun t : Time => b (p t))) : Fin n → S → Path ℝ :=
  vectorBrownianPath (fun t (p : S) => canonicalLogRowResidual b t p.val)
    (fun p => canonicalLogRowResidual_continuous b p.val (hc p.val p.property))

@[simp] theorem canonicalLogRowDriver_apply (b : (Fin n → ℝ) → Fin n → ℝ) {S : Set (LogRowPath n)}
    (hc : ∀ p ∈ S, Continuous (fun t : Time => b (p t))) (i : Fin n) (p : S) (t : Time) :
    canonicalLogRowDriver b hc i p t = canonicalLogRowResidual b t p.val i := rfl

/-- The log row satisfies its additive equation at every time on the trace. -/
theorem canonicalLogRowDriver_equation (b : (Fin n → ℝ) → Fin n → ℝ) {S : Set (LogRowPath n)}
    (hc : ∀ p ∈ S, Continuous (fun t : Time => b (p t))) (i : Fin n) (p : S) (t : Time) :
    p.val t i - p.val 0 i - timeIntegral (fun r => b (p.val r) i) t =
      canonicalLogRowDriver b hc i p t - canonicalLogRowDriver b hc i p 0 := by
  simp only [canonicalLogRowDriver_apply, canonicalLogRowResidual_zero, Pi.zero_apply, sub_zero]
  exact canonicalLogRowResidual_equation b p.val (hc p.val p.property) i t

/-- The canonical residual furnishes the full Brownian family in the trace of
the ambient canonical filtration. -/
theorem canonicalLogRowDriver_brownian {μ : Measure (LogRowPath n)} [IsProbabilityMeasure μ]
    {S : Set (LogRowPath n)} (hS : MeasurableSet S) (hfull : ∀ᵐ p ∂μ, p ∈ S)
    {b : (Fin n → ℝ) → Fin n → ℝ} (hb : Measurable b)
    (hc : ∀ p ∈ S, Continuous (fun t : Time => b (p t))) (hTest : CanonicalLogRowSpectralIdentities μ b) :
    isBrownianFamily (canonicalLogRowTraceMeasure μ S) (canonicalLogRowTraceFiltration S)
      (canonicalLogRowDriver b hc) := by
  let : IsProbabilityMeasure (canonicalLogRowTraceMeasure μ S) :=
    canonicalLogRowTraceMeasure_probability μ hS hfull
  let W (t : Time) (p : S) := canonicalLogRowResidual b t p.val
  have hWa : StronglyAdapted (canonicalLogRowTraceFiltration S) W := fun t =>
    (canonicalLogRowResidual_adapted hb t).comp_measurable (comap_measurable (Subtype.val : S → LogRowPath n))
  have hWc (p : S) : Continuous (fun t => W t p) :=
    canonicalLogRowResidual_continuous b p.val (hc p.val p.property)
  have hW0 : W 0 =ᵐ[canonicalLogRowTraceMeasure μ S] 0 :=
    ae_of_all _ fun p => canonicalLogRowResidual_zero b p.val
  change isBrownianFamily _ _ (vectorBrownianPath W hWc)
  apply isBrownianFamily_of_vector_trig_martingales (canonicalLogRowTraceFiltration S) W hWa hWc hW0
  · intro ξ
    exact trace_spectral_martingale hS hfull hb hTest ξ Real.cos Real.continuous_cos.measurable
      (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one q) (Or.inl rfl)
  · intro ξ
    exact trace_spectral_martingale hS hfull hb hTest ξ Real.sin Real.continuous_sin.measurable
      (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one q) (Or.inr rfl)

end LaguerrePolyaEvolutions
