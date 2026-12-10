module

public import InterlacingDiffusions.Stochastic.ReflectedYWLocalCoefficients
public import InterlacingDiffusions.Stochastic.PositiveClosedExit
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Analysis.DiffusionNoise
public import InterlacingDiffusions.Analysis.ScalarDiffusionScale

/-! An actual scalar diffusion up to a compact interior exit, constructed from
the checked reflected YW solution. Reflection at auxiliary exterior walls is
proved absent up to the exit of the smaller interval. This constructs a stopped
SDE and its actual killed marginal measures; it asserts no density, semigroup,
endpoint classification, or scalar Siegmund duality. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Positive exactly in the strict scalar interior. -/
def scalarInteriorSensor {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => min (X t ω - l) (u - X t ω)

/-- The literal bounded first exit of the strict scalar interval. -/
def scalarInteriorExit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  boundedClosedExitTime (scalarInteriorSensor X l u) T

theorem scalarInteriorSensor_continuous {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ)
    (ω : Ω) (hX : Continuous (fun t => X t ω)) :
    Continuous (fun t => scalarInteriorSensor X l u t ω) :=
  (hX.sub continuous_const).min (continuous_const.sub hX)

theorem scalarInteriorSensor_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (scalarInteriorSensor X l u) := by
  intro t
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    (((hX t).sub stronglyMeasurable_const).prodMk (stronglyMeasurable_const.sub (hX t)))

theorem scalarInteriorExit_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (fun t => X t ω)) :
    IsStoppingTime ℱ (fun ω => (scalarInteriorExit X l u T ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
    (scalarInteriorSensor_adapted ℱ X l u hXa)
    (fun ω => scalarInteriorSensor_continuous X l u ω (hXc ω)) T

theorem scalarInteriorExit_pos {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0)
    (ω : Ω) (hXc : Continuous (fun t => X t ω)) (hT : 0 < T)
    (hl : l < X 0 ω) (hu : X 0 ω < u) : 0 < scalarInteriorExit X l u T ω := by
  apply boundedClosedExitTime_pos_of_positive_initial
    (scalarInteriorSensor X l u) T ω (scalarInteriorSensor_continuous X l u ω hXc) _ hT
  exact lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)

/-- The smaller closed interval contains the entire exit prefix, including
its endpoint. The positive initial margin ensures a nonempty strict prefix. -/
theorem scalarInteriorExit_bounds {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0)
    (ω : Ω) (hXc : Continuous (fun t => X t ω)) (hT : 0 < T)
    (hl : l < X 0 ω) (hu : X 0 ω < u) {t : ℝ≥0}
    (ht : t ≤ scalarInteriorExit X l u T ω) : X t ω ∈ Icc l u := by
  have hτ := scalarInteriorExit_pos X l u T ω hXc hT hl hu
  have hclosed : IsClosed {s | 0 ≤ scalarInteriorSensor X l u s ω} :=
    isClosed_le continuous_const (scalarInteriorSensor_continuous X l u ω hXc)
  have hsub : closure (Iio (scalarInteriorExit X l u T ω)) ⊆
      {s | 0 ≤ scalarInteriorSensor X l u s ω} := by
    apply closure_minimal _ hclosed
    intro s hs
    exact (boundedClosedExitTime_before (scalarInteriorSensor X l u) T ω s hs).le
  rw [closure_Iio' (show (Iio (scalarInteriorExit X l u T ω) : Set ℝ≥0).Nonempty from ⟨0, hτ⟩)] at hsub
  have hp := hsub ht
  change 0 ≤ min (X t ω - l) (u - X t ω) at hp
  exact ⟨sub_nonneg.mp (le_min_iff.mp hp).1, sub_nonneg.mp (le_min_iff.mp hp).2⟩

/-- Actual contact measures force both pushes to vanish on a strict interior
prefix of any constructed two-wall solution. -/
theorem scalar_regulators_zero_on_interior {z l u : C(ℝ≥0, ℝ)}
    (S : Reflection.TwoWallSolution z l u) (T : ℝ≥0)
    (hinner : ∀ t, t ≤ T → l t < S.path t ∧ S.path t < u t) :
    S.lowerPush T = 0 ∧ S.upperPush T = 0 := by
  constructor
  · have hz : S.lowerPush.measure (Ioc 0 T) = 0 :=
      measure_mono_null (fun t ht => (hinner t ht.2).1) S.lower_contact
    have he := Reflection.stieltjes_eq_of_measure_Ioc_zero S.lowerPush (show (0 : ℝ≥0) ≤ T from zero_le) hz
    exact he.symm.trans S.lower_zero
  · have hz : S.upperPush.measure (Ioc 0 T) = 0 :=
      measure_mono_null (fun t ht => (hinner t ht.2).2) S.upper_contact
    have he := Reflection.stieltjes_eq_of_measure_Ioc_zero S.upperPush (show (0 : ℝ≥0) ≤ T from zero_le) hz
    exact he.symm.trans S.upper_zero

/-- Genuine scalar Brownian integral data through the smaller interval's exit.
The martingale is an actual continuation, with every terminal characterized by
its canonical predictable-L² Brownian integral, rather than a formal symbol. -/
structure ScalarCompactStoppedSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (l u x : ℝ) (T : ℝ≥0) where
  path : ℝ≥0 → Ω → ℝ
  integral : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ ω, path 0 ω = x
  integral_adapted : StronglyAdapted ℱ integral
  integral_martingale : Martingale integral ℱ P
  integral_continuous : ∀ᵐ ω ∂P, Continuous (fun t => integral t ω)
  integral_memLp : ∀ t, MemLp (integral t) 2 P
  integral_terminal : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun s ω => σ (path s ω)) t ∧
      integral t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  equation : ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit path l u T ω →
    path t ω = x + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (path r.toNNReal ω)) + integral t ω

/-- Construct the actual unreflected scalar SDE through a nontrivial compact
interior exit. All coefficient conditions are confined to `[A,C]`. Auxiliary
reflection is proved to have vanished throughout the smaller exit prefix. -/
theorem exists_scalar_compact_stopped_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (A l x u C : ℝ) (hAl : A < l) (hlx : l < x)
    (hxu : x < u) (huC : u < C) (Lb : ℝ≥0)
    (hbL : LipschitzOnWith Lb b (Icc A C)) (hσ : ContinuousOn σ (Icc A C))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ z ∈ Icc A C, ∀ w ∈ Icc A C,
      z ≠ w → (σ z - σ w)^2 ≤ (K : ℝ) * ρ |z-w|)
    (T : ℝ≥0) (hT : 0 < T) :
    Nonempty (ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T) := by
  let lower : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ A
  let upper : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ C
  obtain ⟨D, M, hwalls, hXa, _hnet, hinit, hMa, hMm, hMc, hM2, heq, hterm⟩ :=
    exists_yw_reflected_on_compact_prefix hB ℱ hBa hind hnull b σ A C
      (hAl.trans (hlx.trans (hxu.trans huC))).le Lb hbL hσ hρ K hnoise
      (fun _ => x) stronglyMeasurable_const lower upper
      (fun _ => measurable_const) (fun _ => measurable_const) T
      (fun _ _ _ => hAl.trans (hlx.trans (hxu.trans huC)))
      (fun _ => (hAl.trans hlx).le) (fun _ => (hxu.trans huC).le)
      (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
  let X := additiveReflectedPath D
  have hXc : ∀ ω, Continuous (fun t => X t ω) := fun ω => (Reflection.globalMap (D ω)).continuous
  have hpush : ∀ ω t, t ≤ scalarInteriorExit X l u T ω →
      additiveReflectedLower D ω t = 0 ∧ additiveReflectedUpper D ω t = 0 := by
    intro ω t ht
    apply scalar_regulators_zero_on_interior (Reflection.globalSolution (D ω)) t
    intro s hs
    have hb := scalarInteriorExit_bounds X l u T ω (hXc ω) hT
      (by change l < additiveReflectedPath D 0 ω; rw [hinit ω]; exact hlx) (by change additiveReflectedPath D 0 ω < u; rw [hinit ω]; exact hxu) (hs.trans ht)
    have hL : (D ω).lower s = A := by
      rw [(hwalls ω).1]
      rfl
    have hU : (D ω).upper s = C := by
      rw [(hwalls ω).2]
      rfl
    rw [hL, hU]
    exact ⟨hAl.trans_le hb.1, hb.2.trans_lt huC⟩
  refine ⟨{ path := X
            integral := M
            adapted := hXa
            continuous_path := hXc
            initial := hinit
            integral_adapted := hMa
            integral_martingale := hMm
            integral_continuous := hMc
            integral_memLp := hM2
            integral_terminal := hterm
            equation := ?_ }⟩
  filter_upwards [heq] with ω he t ht
  have h := he t (ht.trans (boundedClosedExitTime_le (scalarInteriorSensor X l u) T ω))
  rw [(hpush ω t ht).1, (hpush ω t ht).2, add_zero, sub_zero] at h
  exact h


namespace ScalarCompactStoppedSDE
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}

/-- The constructed law is killed at the literal scalar first-exit clock capped
at `T`. Thus this represents the compact-exit law at observation times `t<T`;
the artificial horizon itself is killed, even if no spatial exit has occurred. -/
def killedLaw (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T)
    (t : ℝ≥0) : Measure ℝ :=
  Measure.map (S.path t) (P.restrict {ω | t < scalarInteriorExit S.path l u T ω})

theorem exit_isStoppingTime (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T) :
    IsStoppingTime ℱ (fun ω => (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0)) :=
  scalarInteriorExit_isStoppingTime ℱ S.path l u T S.adapted S.continuous_path

theorem exit_pos (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T)
    (hT : 0 < T) (hlx : l < x) (hxu : x < u) (ω : Ω) :
    0 < scalarInteriorExit S.path l u T ω :=
  scalarInteriorExit_pos S.path l u T ω (S.continuous_path ω) hT
    (by rw [S.initial]; exact hlx) (by rw [S.initial]; exact hxu)

theorem survival_measurableSet (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T)
    (t : ℝ≥0) : MeasurableSet[ℱ t] {ω | t < scalarInteriorExit S.path l u T ω} := by
  have h := S.exit_isStoppingTime t
  simpa only [WithTop.coe_le_coe, compl_ofPred, not_le] using h.compl

/-- The mass is exactly survival probability, so killing produces an actual
subprobability measure, including any mass lost by the bounded exit. -/
theorem killedLaw_mass (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T)
    (t : ℝ≥0) :
    S.killedLaw t univ = P {ω | t < scalarInteriorExit S.path l u T ω} := by
  rw [killedLaw, Measure.map_apply ((S.adapted t).mono (ℱ.le t)).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

/-- The artificial cap is itself killed. Observe strictly before `T` to obtain
the marginal before the spatial compact exit. -/
theorem killedLaw_at_cap (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T) :
    S.killedLaw T = 0 := by
  have he : {ω | T < scalarInteriorExit S.path l u T ω} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_lt_of_ge (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω)
  simp [killedLaw, he]

theorem killedLaw_mass_le_one (S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ b l u x T)
    (t : ℝ≥0) : S.killedLaw t univ ≤ 1 := by
  rw [S.killedLaw_mass t]
  exact prob_le_one

end ScalarCompactStoppedSDE

/-- The source noise coefficient `sqrt(2a)` and the source modulus for
`sqrt(a)` feed the genuine stopped constructor with the required factor two.
These are compact restrictions of (R) and (YW), not added global extensions. -/
theorem exists_scalar_compact_stopped_diffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (Lb : ℝ≥0) (hbL : LipschitzOnWith Lb b (Icc A C))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ z ∈ Icc A C, ∀ w ∈ Icc A C,
      z ≠ w → |Real.sqrt (a z) - Real.sqrt (a w)|^2 ≤ ρ |z-w|)
    (T : ℝ≥0) (hT : 0 < T) :
    Nonempty (ScalarCompactStoppedSDE P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b l u x T) := by
  apply exists_scalar_compact_stopped_sde hB ℱ hBa hind hnull b
    (fun z => Real.sqrt (2 * a z)) A l x u C hAl hlx hxu huC Lb hbL
    ((continuousOn_const.mul (R.diffusion.continuousOn.mono hI)).sqrt) hρ 2 _ T hT
  intro z hz w hw hzw
  have hn := diffusionNoise_modulus a ρ z w (hnoise z hz w hw hzw)
  simpa only [sq_abs, NNReal.coe_ofNat] using hn

end InterlacingDiffusions.Stochastic
