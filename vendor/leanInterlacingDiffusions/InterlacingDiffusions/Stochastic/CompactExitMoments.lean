module

public import InterlacingDiffusions.Stochastic.ScalarStoppedMoments
public import LaguerreEvolution.Internal.BoundedProcessExpectation
import Mathlib.Tactic

/-! Actual small-time moment bounds for compact scalar prefixes. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarStoppedMoments
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- The actual state stopped at its scalar compact exit. -/
def compactStoppedPath (t : ℝ≥0) (ω : Ω) : ℝ :=
  S.path (min t (scalarInteriorExit S.path l u T ω)) ω

lemma compactStoppedPath_continuous (ω : Ω) : Continuous (fun t => S.compactStoppedPath t ω) :=
  (S.continuous_path ω).comp (continuous_id.min continuous_const)

lemma compactStoppedPath_mem (hT : 0<T) (hlx : l<x) (hxu : x<u) (t : ℝ≥0) (ω : Ω) :
    S.compactStoppedPath t ω ∈ Icc l u :=
  S.prefix_bounds hT hlx hxu ω (min_le_right _ _)

lemma compactStoppedPath_adapted : StronglyAdapted ℱ S.compactStoppedPath := by
  have ha := S.adapted.stoppedProcess S.continuous_path S.exit_isStoppingTime
  convert ha using 1
  ext t ω
  simp only [compactStoppedPath, stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]

/-- Compactness supplies the domination and actual expectation/time interchange
for any continuous compact-state observable. -/
theorem compactStoppedPath_test (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∀t, Integrable (fun ω => f (S.compactStoppedPath t ω)) P) ∧
    Continuous (fun t => ∫ω, f (S.compactStoppedPath t ω) ∂P) ∧
    ∀t : ℝ≥0, Integrable (fun ω => ∫r in Ioc (0:ℝ) (t:ℝ), f (S.compactStoppedPath r.toNNReal ω)) P ∧
      (∫ω, (∫r in Ioc (0:ℝ) (t:ℝ), f (S.compactStoppedPath r.toNNReal ω)) ∂P) =
        ∫r in Ioc (0:ℝ) (t:ℝ), ∫ω, f (S.compactStoppedPath r.toNNReal ω) ∂P := by
  let H := fun t ω => f (S.compactStoppedPath t ω)
  have hm (t) : AEStronglyMeasurable (H t) P := by
    have hZ := (S.compactStoppedPath_adapted t).mono (ℱ.le t)
    exact (hf.comp_stronglyMeasurable hZ).aestronglyMeasurable
  have hc : ∀ᵐω ∂P, Continuous (fun t => H t ω) := Eventually.of_forall fun ω =>
    hf.comp (S.compactStoppedPath_continuous ω)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  have hb : ∀ᵐω ∂P, ∀t, ‖H t ω‖≤(C:ℝ) := Eventually.of_forall fun ω t =>
    (hD _ (S.compactStoppedPath_mem hT hlx hxu t ω)).trans (le_max_left _ _)
  exact ⟨fun t => Integrable.of_bound (hm t) C (hb.mono fun _ hh => hh t),
    bounded_process_expectation_continuous H hm hc C hb,
    bounded_process_time_expectation H hm hc C hb⟩

/-- Actual moment recursion derived from the original scalar SDE, with compact
coefficient bounds and no supplied expectation-interchange hypothesis. -/
theorem compact_moment_recursion (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (hac : ContinuousOn a (Icc l u)) (hbc : ContinuousOn b (Icc l u))
    (A B D : ℝ) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (ha : ∀z∈Icc l u,0≤a z) (haA : ∀z∈Icc l u,a z≤A)
    (hb : ∀z∈Icc l u,|b z|≤B) (hz : ∀z∈Icc l u,|z-x|≤D)
    (m : ℕ) (t : ℝ≥0) (ht : t≤T) :
    (∫ω, displacement x (m+1) (S.compactStoppedPath t ω) ∂P) ≤
      generatorCoeff A B D m * ∫r in Ioc (0:ℝ) (t:ℝ),
        ∫ω, displacement x m (S.compactStoppedPath r.toNNReal ω) ∂P := by
  let τ := scalarInteriorExit S.path l u T
  let c := generatorCoeff A B D m
  let f := displacement x (m+1)
  let g := displacement x m
  have hfc : ContDiff ℝ 2 f := by dsimp only [f]; unfold displacement; fun_prop
  have hgc : Continuous g := by dsimp only [g]; unfold displacement; fun_prop
  obtain ⟨hfi,hLi,he⟩ := S.prefix_dynkin_local C hC hT hlx hxu ha
    isOpen_univ f hfc.contDiffOn (subset_univ _) t ht
  obtain ⟨hgi,hge⟩ := S.compactStoppedPath_test hT hlx hxu g hgc |>.2.2 t
  have hpoint (ω : Ω) :
      (∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) ≤
        c * ∫r in Ioc (0:ℝ) (t:ℝ), g (S.compactStoppedPath r.toNNReal ω) := by
    have hZc := S.compactStoppedPath_continuous ω
    have hZb := S.compactStoppedPath_mem hT hlx hxu
    have hf1 : Continuous (deriv f) := by rw [show f=displacement x (m+1) from rfl,deriv_displacement_succ]; fun_prop
    have hf2 : Continuous (deriv (deriv f)) := by rw [show f=displacement x (m+1) from rfl,deriv2_displacement_succ]; fun_prop
    have hLc : Continuous (fun r : ℝ => scalarDiffusionGenerator a b f (S.compactStoppedPath r.toNNReal ω)) :=
      (((hac.comp_continuous hZc (fun s => hZb s ω)).mul (hf2.comp hZc)).add
        ((hbc.comp_continuous hZc (fun s => hZb s ω)).mul (hf1.comp hZc))).comp continuous_real_toNNReal
    have hPc : Continuous (fun r : ℝ => g (S.compactStoppedPath r.toNNReal ω)) :=
      (hgc.comp hZc).comp continuous_real_toNNReal
    have heq : (∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), scalarDiffusionGenerator a b f (S.path r.toNNReal ω)) =
      ∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), scalarDiffusionGenerator a b f (S.compactStoppedPath r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp [compactStoppedPath]
      rw [min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _))]
    rw [heq]
    calc
      _ ≤ ∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), c*g (S.compactStoppedPath r.toNNReal ω) := by
        apply setIntegral_mono_on
          (hLc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((continuous_const.mul hPc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc
        intro r _
        exact generator_displacement_le hA hB hD
          (ha _ (hZb _ ω)) (haA _ (hZb _ ω)) (hb _ (hZb _ ω)) (hz _ (hZb _ ω)) m
      _ = c * ∫r in Ioc (0:ℝ) (min t (τ ω):ℝ), g (S.compactStoppedPath r.toNNReal ω) := integral_const_mul _ _
      _ ≤ c * ∫r in Ioc (0:ℝ) (t:ℝ), g (S.compactStoppedPath r.toNNReal ω) := by
        apply mul_le_mul_of_nonneg_left _ (generatorCoeff_nonneg hA hB hD m)
        apply setIntegral_mono_set (hPc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun r => displacement_nonneg x _ m)
        exact Eventually.of_forall fun r hr => ⟨hr.1,hr.2.trans (by exact_mod_cast min_le_left t (τ ω))⟩
  have hle := integral_mono_ae hLi (hgi.const_mul c) (Eventually.of_forall hpoint)
  rw [integral_const_mul,hge] at hle
  have hzero : f x=0 := by simp [f,displacement]
  rw [hzero,sub_zero] at he
  exact he.trans_le hle

/-- High even moments at every actual compact-stopped scalar time. -/
theorem compact_moment_bound (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (hac : ContinuousOn a (Icc l u)) (hbc : ContinuousOn b (Icc l u))
    (A B D : ℝ) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (ha : ∀z∈Icc l u,0≤a z) (haA : ∀z∈Icc l u,a z≤A)
    (hb : ∀z∈Icc l u,|b z|≤B) (hz : ∀z∈Icc l u,|z-x|≤D)
    (m : ℕ) (t : ℝ≥0) (ht : t≤T) :
    (∫ω, displacement x m (S.compactStoppedPath t ω) ∂P) ≤
      momentConstant (generatorCoeff A B D) m * (t:ℝ)^m := by
  apply moment_bound_of_recursion (fun m => generatorCoeff_nonneg hA hB hD m)
    (fun m => (S.compactStoppedPath_test hT hlx hxu (displacement x m) (by unfold displacement; fun_prop)).2.1)
    (fun t _ => by simp [displacement])
    (fun m t ht => S.compact_moment_recursion C hC hT hlx hxu hac hbc A B D hA hB hD ha haA hb hz m t ht)
    m t ht

/-- Polynomial small-time tails for the actual stopped scalar diffusion. -/
theorem compact_moment_tail (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (hac : ContinuousOn a (Icc l u)) (hbc : ContinuousOn b (Icc l u))
    (A B D : ℝ) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (ha : ∀z∈Icc l u,0≤a z) (haA : ∀z∈Icc l u,a z≤A)
    (hb : ∀z∈Icc l u,|b z|≤B) (hz : ∀z∈Icc l u,|z-x|≤D)
    (m : ℕ) (t : ℝ≥0) (ht : t≤T) (δ : ℝ) (hδ : 0<δ) :
    δ^(2*m) * P.real {ω | δ≤|S.compactStoppedPath t ω-x|} ≤
      momentConstant (generatorCoeff A B D) m * (t:ℝ)^m := by
  apply tail_of_moment _ x δ _ t m hδ
    (S.integrable_prefix_test hT hlx hxu (displacement x m) (by unfold displacement; fun_prop) t)
  exact S.compact_moment_bound C hC hT hlx hxu hac hbc A B D hA hB hD ha haA hb hz m t ht

/-- Compact continuity produces all numerical coefficient bounds. Thus the
small-time constants are consequences of the scalar local regularity inputs. -/
theorem exists_compact_moment_bounds (C : ℝ≥0)
    (hC : ∀ᵐω ∂P, ∀t, ‖S.noise t ω‖≤(C:ℝ))
    (hT : 0<T) (hlx : l<x) (hxu : x<u)
    (hac : ContinuousOn a (Icc l u)) (hbc : ContinuousOn b (Icc l u))
    (ha : ∀z∈Icc l u,0≤a z) :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀m t, t≤T →
      (∫ω, displacement x m (S.compactStoppedPath t ω) ∂P) ≤ K m*(t:ℝ)^m ∧
      ∀δ : ℝ, 0<δ → δ^(2*m)*P.real {ω | δ≤|S.compactStoppedPath t ω-x|} ≤ K m*(t:ℝ)^m := by
  obtain ⟨A₀,hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hbc
  let A := max A₀ 0
  let B := max B₀ 0
  let D := u-l
  have hA : 0≤A := le_max_right _ _
  have hB : 0≤B := le_max_right _ _
  have hD : 0≤D := by dsimp [D]; linarith
  have haA : ∀z∈Icc l u,a z≤A := fun z hz =>
    (le_abs_self _).trans ((hA₀ z hz).trans (le_max_left _ _))
  have hb : ∀z∈Icc l u,|b z|≤B := fun z hz => (hB₀ z hz).trans (le_max_left _ _)
  have hz : ∀z∈Icc l u,|z-x|≤D := by
    intro z hz
    rw [abs_le]
    dsimp [D]
    constructor <;> linarith [hz.1,hz.2]
  refine ⟨momentConstant (generatorCoeff A B D),
    fun m => momentConstant_nonneg (fun n => generatorCoeff_nonneg hA hB hD n) m,?_⟩
  intro m t ht
  exact ⟨S.compact_moment_bound C hC hT hlx hxu hac hbc A B D hA hB hD ha haA hb hz m t ht,
    fun δ hδ => S.compact_moment_tail C hC hT hlx hxu hac hbc A B D hA hB hD ha haA hb hz m t ht δ hδ⟩

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
