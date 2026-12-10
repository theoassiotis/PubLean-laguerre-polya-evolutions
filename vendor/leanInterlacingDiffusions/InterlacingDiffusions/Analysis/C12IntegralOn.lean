module

public import InterlacingDiffusions.Analysis.C12IntegralGenerator

/-! Compact terminal-set adapters, including restricted ambient volume.  The
ambient measure may be infinite; only its actual compact-set finiteness is used.
No regularity of the terminal parameter outside the specified compact set is
required. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section

open Set MeasureTheory Function
open scoped BigOperators

namespace InterlacingDiffusions.Analysis

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- The actual measure induced on a compact subtype is finite whenever the
ambient measure is finite on compact sets. -/
lemma isFiniteMeasure_compactSubtype (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {K : Set A} (hK : IsCompact K) :
    IsFiniteMeasure (μ.comap (Subtype.val : K → A)) := by
  constructor
  rw [comap_subtype_coe_apply hK.measurableSet]
  simpa only [image_univ,Subtype.range_coe] using hK.measure_lt_top (μ := μ)

namespace C12JetsOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set (ℝ × E)} {K : Set A} {F : A → ℝ → E → ℝ}

/-- Genuine local jets for an actual compact set integral.  The terminal jets
are required only for members of K; continuity is joint on U times the compact
subtype, and no bound or interchange hypothesis is supplied. -/
def integralOn (μ : Measure A) [IsFiniteMeasureOnCompacts μ] (hK : IsCompact K)
    (J : ∀ a : K, C12JetsOn U (F a)) (hU : IsOpen U)
    (hF : ContinuousOn (fun q : (ℝ × E) × K => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ)) :
    C12JetsOn U (fun t x => ∫ a in K, F a t x ∂μ) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI := isFiniteMeasure_compactSubtype μ hK
  let ν : Measure K := μ.comap Subtype.val
  let G : ℝ → E → ℝ := fun t x => ∫ a : K, F a t x ∂ν
  have L : C12JetsOn U G := integral ν J hU hF ht hx hxx
  have heq : G = (fun t x => ∫ a in K, F a t x ∂μ) := by
    funext t x
    exact integral_subtype_comap hK.measurableSet (fun a => F a t x)
  exact L.congr hU (fun p _ => congrFun (congrFun heq p.1) p.2)

/-- A signed continuous terminal test gives genuine local jets for the actual
weighted compact set integral against an ambient, possibly infinite, measure. -/
def weightedIntegralOn (μ : Measure A) [IsFiniteMeasureOnCompacts μ] (hK : IsCompact K)
    (J : ∀ a : K, C12JetsOn U (F a)) (w : A → ℝ) (hw : ContinuousOn w K) (hU : IsOpen U)
    (hF : ContinuousOn (fun q : (ℝ × E) × K => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ)) :
    C12JetsOn U (fun t x => ∫ a in K, w a * F a t x ∂μ) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI := isFiniteMeasure_compactSubtype μ hK
  let ν : Measure K := μ.comap Subtype.val
  have hw' : Continuous (fun a : K => w a) := by
    apply continuousOn_univ.mp
    exact hw.comp continuous_subtype_val.continuousOn (fun a _ => a.property)
  let G : ℝ → E → ℝ := fun t x => ∫ a : K, w a * F a t x ∂ν
  have L : C12JetsOn U G := weightedIntegral ν J (fun a : K => w a) hw' hU hF ht hx hxx
  have heq : G = (fun t x => ∫ a in K, w a * F a t x ∂μ) := by
    funext t x
    exact integral_subtype_comap hK.measurableSet (fun a => w a * F a t x)
  exact L.congr hU (fun p _ => congrFun (congrFun heq p.1) p.2)

/-- A continuous compactly supported terminal test yields the actual integral
over the whole ambient terminal space.  Only its compact support is used for
regularity and domination. -/
def compactlyWeightedIntegral (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (w : A → ℝ) (hw : Continuous w) (hwc : HasCompactSupport w)
    (J : ∀ a : tsupport w, C12JetsOn U (F a)) (hU : IsOpen U)
    (hF : ContinuousOn (fun q : (ℝ × E) × tsupport w => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × E) × tsupport w => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × E) × tsupport w => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × E) × tsupport w => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ)) :
    C12JetsOn U (fun t x => ∫ a, w a * F a t x ∂μ) := by
  let L := weightedIntegralOn μ hwc J w hw.continuousOn hU hF ht hx hxx
  apply L.congr hU
  intro p _
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun a ha => by
    rw [image_eq_zero_of_notMem_tsupport ha,zero_mul])

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The actual weighted terminal integrand is integrable on the ambient space,
not merely assigned the totalized Bochner integral. -/
lemma integrable_compact_weight (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (w : A → ℝ) (hw : Continuous w) (hwc : HasCompactSupport w)
    (hF : ContinuousOn (fun q : (ℝ × E) × tsupport w => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    {t : ℝ} {x : E} (hp : (t,x) ∈ U) : Integrable (fun a => w a * F a t x) μ := by
  have hslice : Continuous (fun a : tsupport w => F a t x) := by
    apply continuousOn_univ.mp
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun a _ => ⟨hp,mem_univ a⟩)
  have hF' : ContinuousOn (fun a => F a t x) (tsupport w) :=
    continuousOn_iff_continuous_domRestrict.mpr hslice
  have hi : IntegrableOn (fun a => w a * F a t x) (tsupport w) μ :=
    (hw.continuousOn.mul hF').integrableOn_compact hwc
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro a ha
  by_contra hn
  exact ha (by simp only [image_eq_zero_of_notMem_tsupport hn,zero_mul])

section JetFormulas

variable (μ : Measure A) [IsFiniteMeasureOnCompacts μ] (hK : IsCompact K)
variable (J : ∀ a : K, C12JetsOn U (F a)) (hU : IsOpen U)
variable (hF : ContinuousOn (fun q : (ℝ × E) × K => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
variable (ht : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
variable (hx : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
variable (hxx : ContinuousOn (fun q : (ℝ × E) × K => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ))

lemma integralOn_time (t : ℝ) (x : E) :
    (integralOn μ hK J hU hF ht hx hxx).time t x =
      ∫ a : K, (J a).time t x ∂(μ.comap Subtype.val) := rfl

lemma integralOn_space (t : ℝ) (x : E) :
    (integralOn μ hK J hU hF ht hx hxx).space t x =
      ∫ a : K, (J a).space t x ∂(μ.comap Subtype.val) := rfl

lemma integralOn_hessian (t : ℝ) (x : E) :
    (integralOn μ hK J hU hF ht hx hxx).hessian t x =
      ∫ a : K, (J a).hessian t x ∂(μ.comap Subtype.val) := rfl

lemma weightedIntegralOn_time (w : A → ℝ) (hw : ContinuousOn w K) (t : ℝ) (x : E) :
    (weightedIntegralOn μ hK J w hw hU hF ht hx hxx).time t x =
      ∫ a : K, w a * (J a).time t x ∂(μ.comap Subtype.val) := rfl

lemma weightedIntegralOn_space (w : A → ℝ) (hw : ContinuousOn w K) (t : ℝ) (x : E) :
    (weightedIntegralOn μ hK J w hw hU hF ht hx hxx).space t x =
      ∫ a : K, w a • (J a).space t x ∂(μ.comap Subtype.val) := rfl

lemma weightedIntegralOn_hessian (w : A → ℝ) (hw : ContinuousOn w K) (t : ℝ) (x : E) :
    (weightedIntegralOn μ hK J w hw hU hF ht hx hxx).hessian t x =
      ∫ a : K, w a • (J a).hessian t x ∂(μ.comap Subtype.val) := rfl

end JetFormulas
section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Set (ℝ × (ι → ℝ))} {G : A → ℝ → (ι → ℝ) → ℝ}

/-- The actual signed compact set integral satisfies the backward equation
whenever its genuine local terminal family does. -/
lemma weightedIntegralOn_generator_zero (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (hK : IsCompact K) (J : ∀ z : K, C12JetsOn V (G z)) (hV : IsOpen V)
    (hF : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × K => G q.2 q.1.1 q.1.2) (V ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × K => (J q.2).time q.1.1 q.1.2) (V ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × K => (J q.2).space q.1.1 q.1.2) (V ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × K => (J q.2).hessian q.1.1 q.1.2) (V ×ˢ univ))
    (w : A → ℝ) (hw : ContinuousOn w K) (a b : ι → ℝ)
    {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ V)
    (hPDE : ∀ z : K, (J z).time t x + ∑ i, (a i * (J z).secondPartial i i t x +
      b i * (J z).partial i t x) = 0) :
    (weightedIntegralOn μ hK J w hw hV hF ht hx hxx).time t x +
      ∑ i, (a i * (weightedIntegralOn μ hK J w hw hV hF ht hx hxx).secondPartial i i t x +
        b i * (weightedIntegralOn μ hK J w hw hV hF ht hx hxx).partial i t x) = 0 := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ := isFiniteMeasure_compactSubtype μ hK
  have hw' : Continuous (fun z : K => w z) :=
    continuousOn_univ.mp (hw.comp continuous_subtype_val.continuousOn (fun z _ => z.property))
  exact weightedIntegral_generator_zero (μ.comap Subtype.val) J hV hF ht hx hxx
    (fun z : K => w z) hw' a b hp hPDE

/-- The whole-ambient-space compactly weighted test has the actual backward
PDE. This is the compact terminal-test producer used before stopping. -/
lemma compactlyWeightedIntegral_generator_zero (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (w : A → ℝ) (hw : Continuous w) (hwc : HasCompactSupport w)
    (J : ∀ z : tsupport w, C12JetsOn V (G z)) (hV : IsOpen V)
    (hF : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × tsupport w => G q.2 q.1.1 q.1.2) (V ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × tsupport w => (J q.2).time q.1.1 q.1.2) (V ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × tsupport w => (J q.2).space q.1.1 q.1.2) (V ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × tsupport w => (J q.2).hessian q.1.1 q.1.2) (V ×ˢ univ))
    (a b : ι → ℝ) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ V)
    (hPDE : ∀ z : tsupport w, (J z).time t x + ∑ i, (a i * (J z).secondPartial i i t x +
      b i * (J z).partial i t x) = 0) :
    (compactlyWeightedIntegral μ w hw hwc J hV hF ht hx hxx).time t x +
      ∑ i, (a i * (compactlyWeightedIntegral μ w hw hwc J hV hF ht hx hxx).secondPartial i i t x +
        b i * (compactlyWeightedIntegral μ w hw hwc J hV hF ht hx hxx).partial i t x) = 0 :=
  weightedIntegralOn_generator_zero μ hwc J hV hF ht hx hxx w hw.continuousOn a b hp hPDE

end Coordinates
end C12JetsOn
end InterlacingDiffusions.Analysis
