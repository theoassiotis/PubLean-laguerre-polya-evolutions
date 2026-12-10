module

public import GLNSpde.Finite.ClosedGLContinuity
public import GLNSpde.Finite.ClosedGLUniqueness
public import GLNSpde.Finite.ClosedKernelSemigroup
public import GLNSpde.Stochastic.PathStrongMarkov

/-! The actual Markov family on the entire closed nonnegative finite GL chamber. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical BoundedContinuousFunction
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- A strict positive approximation, also valid at rank zero and n=0. -/
def strictWPlusApprox (x : WPlus n) (k : ℕ) : StrictWPlus n := by
  let y (i : Fin n) := x.val i + ((n : ℝ) - (i.val : ℝ)) / ((k : ℝ) + 1)
  have hy : StrictAnti y := by
    intro i j hij
    exact add_lt_add_of_le_of_lt (x.property.1 hij.le)
      ((div_lt_div_iff_of_pos_right (by positivity : 0 < (k : ℝ) + 1)).mpr (by
        have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
        linarith))
  have hp (i : Fin n) : 0 < y i := by
    have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
    exact add_pos_of_nonneg_of_pos (x.property.2 i) (div_pos (by linarith) (by positivity))
  exact ⟨⟨y, hy.antitone, fun i => (hp i).le⟩, hy, hp⟩

theorem strictWPlusApprox_tendsto (x : WPlus n) :
    Tendsto (fun k => (strictWPlusApprox x k).val) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have hi : Tendsto (fun k : ℕ => ((k : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  simpa only [strictWPlusApprox, div_eq_mul_inv, mul_zero, add_zero] using
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hi) :
      Tendsto (fun k : ℕ => x.val i + ((n : ℝ)-(i.val : ℝ)) * ((k : ℝ)+1)⁻¹) atTop
        (𝓝 (x.val i + ((n : ℝ)-(i.val : ℝ))*0)))

theorem denseRange_strictWPlus_val (n : ℕ) : DenseRange (Subtype.val : StrictWPlus n → WPlus n) := by
  intro x
  exact mem_closure_of_tendsto (strictWPlusApprox_tendsto x) (Eventually.of_forall fun k => mem_range_self _)

/-- The constructed closed law agrees exactly with the positive entry law. -/
theorem closedGLFiniteLaw_eq_positive (θ : ℝ) (x : PositiveFiniteRow n) :
    closedGLFiniteLaw θ x.val = positiveFiniteEntryPathLaw θ x :=
  (closedGLFiniteLaw_unique θ x.val _ (positiveFiniteEntryPathLaw_start θ x)
    (positiveFiniteEntryPathLaw_solvesSDE θ x)).symm

/-- In the strict chamber this is exactly the analytic Doob finite path law. -/
theorem closedGLFiniteLaw_eq_strict (θ : ℝ) (x : StrictWPlus n) :
    closedGLFiniteLaw θ x.val = strictGLFiniteLaw θ x := by
  rw [closedGLFiniteLaw_eq_positive θ (⟨x.val, x.property.2⟩ : PositiveFiniteRow n),
    positiveFiniteEntryPathLaw_eq_strict]

/-- The actual closed finite transition probabilities, including all rank strata. -/
def closedGLTransitionKernel (θ : ℝ) (u : Time) : Kernel (WPlus n) (WPlus n) where
  toFun x := (closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map (fun p => p u)
  measurable' := measurable_measure_of_continuous_probability
    (fun x => (closedGLFiniteLaw θ x).map (fun p => p u))
    ((ProbabilityMeasure.continuous_map (continuous_eval_const u)).comp (continuous_closedGLFiniteLaw θ n))

instance closedGLTransitionKernel_markov (θ : ℝ) (u : Time) :
    IsMarkovKernel (closedGLTransitionKernel (n := n) θ u) :=
  ⟨fun _ => by change IsProbabilityMeasure (Measure.map _ _); infer_instance⟩

/-- Weak continuity of the actual marginal probabilities, across every rank stratum. -/
theorem continuous_closedGLTransitionKernel (θ : ℝ) (u : Time) :
    Continuous (fun x : WPlus n => (closedGLTransitionKernel θ u x).toProbabilityMeasure) := by
  change Continuous (fun x : WPlus n => (closedGLFiniteLaw θ x).map (fun p => p u))
  exact (ProbabilityMeasure.continuous_map (continuous_eval_const u)).comp (continuous_closedGLFiniteLaw θ n)

/-- On strict positive rows the closed marginal is exactly the analytic Doob kernel. -/
theorem closedGLTransitionKernel_strict (θ : ℝ) (u : Time) (x : StrictWPlus n) :
    closedGLTransitionKernel θ u x.val = (glStrictDoobKernel θ n u x).map Subtype.val := by
  change (closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))).map (fun p => p u) = _
  rw [closedGLFiniteLaw_eq_strict, strictGLFiniteLaw_terminal]

/-- The bounded continuous transition action of the actual closed process. -/
def closedGLTransitionAction (θ : ℝ) (u : Time) (f : WPlus n →ᵇ ℝ) (x : WPlus n) : ℝ :=
  ∫ p, f (p u) ∂(closedGLFiniteLaw θ x : Measure (Path (WPlus n)))

theorem continuous_closedGLTransitionAction (θ : ℝ) (u : Time) (f : WPlus n →ᵇ ℝ) :
    Continuous (closedGLTransitionAction θ u f) := by
  let F : Path (WPlus n) →ᵇ ℝ := f.compContinuous ⟨fun p => p u, continuous_eval_const u⟩
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp (continuous_closedGLFiniteLaw θ n)

theorem closedGLTransitionAction_bound (θ : ℝ) (u : Time) (f : WPlus n →ᵇ ℝ) (x : WPlus n) :
    ‖closedGLTransitionAction θ u f x‖ ≤ ‖f‖ :=
  (norm_integral_le_of_norm_le_const
    (μ := (closedGLFiniteLaw θ x : Measure (Path (WPlus n))))
    (ae_of_all _ fun p => f.norm_coe_le_norm (p u))).trans_eq (by simp)

def closedGLTransitionActionBCF (θ : ℝ) (u : Time) (f : WPlus n →ᵇ ℝ) : WPlus n →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨closedGLTransitionAction θ u f, continuous_closedGLTransitionAction θ u f⟩ (2*‖f‖)
    (fun a b => (dist_le_norm_add_norm _ _).trans (add_le_add (closedGLTransitionAction_bound θ u f a)
      (closedGLTransitionAction_bound θ u f b)) |>.trans_eq (by ring))

theorem closedGLTransitionKernel_integral (θ : ℝ) (u : Time) (f : WPlus n →ᵇ ℝ) (x : WPlus n) :
    (∫ y, f y ∂closedGLTransitionKernel θ u x) = closedGLTransitionAction θ u f x :=
  integral_map (ContinuousMap.measurable_eval u).aemeasurable f.continuous.measurable.aestronglyMeasurable

theorem closedGLTransitionAction_positive (θ : ℝ) (u : Time) (f : WPlus n →ᵇ ℝ) (x : PositiveFiniteRow n) :
    closedGLTransitionAction θ u f x.val =
      positiveFiniteAction θ u (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩) x := by
  rw [closedGLTransitionAction, closedGLFiniteLaw_eq_positive, ← positiveFiniteStatePathLaw_forget]
  have hm : Measurable (forgetPositiveFinitePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  rw [integral_map (f := fun p : Path (WPlus n) => f (p u)) hm.aemeasurable
    (f.continuous.measurable.comp (ContinuousMap.measurable_eval u)).aestronglyMeasurable]
  rfl

local instance closedGLCompactTimePrefix (s : Time) : CompactSpace (Iic s) := by
  apply isCompact_iff_compactSpace.mp
  rw [← Icc_bot]
  exact isCompact_Icc

/-- Transport of the already checked positive-family past-prefix identity. -/
theorem closedGLFiniteLaw_positive_test (θ : ℝ) (x : PositiveFiniteRow n) (s u : Time)
    (f : WPlus n →ᵇ ℝ) (g : C(Iic s, WPlus n) →ᵇ ℝ) :
    (∫ p, g (pathPrefix s p) * f (p (s+u)) ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus n)))) =
      ∫ p, g (pathPrefix s p) * closedGLTransitionAction θ u f (p s)
        ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))) := by
  let f' := f.compContinuous (⟨Subtype.val, continuous_subtype_val⟩ : C(PositiveFiniteRow n, WPlus n))
  let J (p : C(Iic s, PositiveFiniteRow n)) := (⟨Subtype.val, continuous_subtype_val⟩ : C(PositiveFiniteRow n, WPlus n)).comp p
  let g' := g.compContinuous (⟨J, ContinuousMap.continuous_postcomp _⟩ : C(C(Iic s, PositiveFiniteRow n), C(Iic s, WPlus n)))
  have h := positiveFiniteStatePathLaw_markov_test θ x s u f' g'
  have hm : Measurable (forgetPositiveFinitePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hL : Measurable (fun p : Path (WPlus n) => g (pathPrefix s p) * f (p (s+u))) :=
    (g.continuous.measurable.comp (continuous_pathPrefix s).measurable).mul
      (f.continuous.measurable.comp (ContinuousMap.measurable_eval _))
  have hR : Measurable (fun p : Path (WPlus n) => g (pathPrefix s p) * closedGLTransitionAction θ u f (p s)) :=
    (g.continuous.measurable.comp (continuous_pathPrefix s).measurable).mul
      ((continuous_closedGLTransitionAction θ u f).measurable.comp (ContinuousMap.measurable_eval _))
  rw [closedGLFiniteLaw_eq_positive, ← positiveFiniteStatePathLaw_forget]
  rw [integral_map hm.aemeasurable hL.aestronglyMeasurable, integral_map hm.aemeasurable hR.aestronglyMeasurable]
  have hid (p : Path (PositiveFiniteRow n)) :
      closedGLTransitionAction θ u f (forgetPositiveFinitePath p s) = positiveFiniteAction θ u f' (p s) :=
    closedGLTransitionAction_positive θ u f (p s)
  simp_rw [hid]
  exact h

/-- Weak compact-open continuity extends the actual Markov identity across all ranks. -/
theorem closedGLFiniteLaw_markov_test (θ : ℝ) (x : WPlus n) (s u : Time)
    (f : WPlus n →ᵇ ℝ) (g : C(Iic s, WPlus n) →ᵇ ℝ) :
    (∫ p, g (pathPrefix s p) * f (p (s+u)) ∂(closedGLFiniteLaw θ x : Measure (Path (WPlus n)))) =
      ∫ p, g (pathPrefix s p) * closedGLTransitionAction θ u f (p s)
        ∂(closedGLFiniteLaw θ x : Measure (Path (WPlus n))) := by
  let G : Path (WPlus n) →ᵇ ℝ := g.compContinuous ⟨pathPrefix s, continuous_pathPrefix s⟩
  let F : Path (WPlus n) →ᵇ ℝ := f.compContinuous ⟨fun p => p (s+u), continuous_eval_const _⟩
  let R : Path (WPlus n) →ᵇ ℝ := (closedGLTransitionActionBCF θ u f).compContinuous ⟨fun p => p s, continuous_eval_const _⟩
  have hseq := strictWPlusApprox_tendsto x
  have hL := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G*F)).comp
    (continuous_closedGLFiniteLaw θ n)).continuousAt.tendsto.comp hseq
  have hR := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G*R)).comp
    (continuous_closedGLFiniteLaw θ n)).continuousAt.tendsto.comp hseq
  have he : (fun k => ∫ p, (G*F) p ∂(closedGLFiniteLaw θ (strictWPlusApprox x k).val : Measure (Path (WPlus n)))) =
      fun k => ∫ p, (G*R) p ∂(closedGLFiniteLaw θ (strictWPlusApprox x k).val : Measure (Path (WPlus n))) :=
    funext fun k => closedGLFiniteLaw_positive_test θ
      (⟨(strictWPlusApprox x k).val, (strictWPlusApprox x k).property.2⟩ : PositiveFiniteRow n) s u f g
  change Tendsto (fun k => ∫ p, (G*F) p ∂(closedGLFiniteLaw θ (strictWPlusApprox x k).val : Measure (Path (WPlus n)))) atTop _ at hL
  rw [he] at hL
  exact tendsto_nhds_unique hL hR

/-- Deterministic-time conditional Markov identity for every bounded
continuous terminal observable, on the literal canonical past, including
tied starts. -/
theorem closedGLFiniteLaw_markov_continuous (θ : ℝ) (a : WPlus n) (s u : Time)
    (f : WPlus n →ᵇ ℝ) :
    condExp (pathFiltration s) (closedGLFiniteLaw θ a : Measure (Path (WPlus n)))
      (fun p => f (p (s+u))) =ᵐ[(closedGLFiniteLaw θ a : Measure (Path (WPlus n)))]
        fun p => closedGLTransitionAction θ u f (p s) := by
  let P : Measure (Path (WPlus n)) := closedGLFiniteLaw θ a
  let Y (p : Path (WPlus n)) := closedGLTransitionAction θ u f (p s)
  let Z (p : Path (WPlus n)) := f (p (s+u))
  have hYa : StronglyMeasurable[pathFiltration s] Y :=
    (continuous_closedGLTransitionAction θ u f).measurable.stronglyMeasurable.comp_measurable
      (pathFiltration_measurable_eval s s le_rfl)
  have hYm : Measurable Y := (hYa.mono (pathFiltration.le s)).measurable
  have hZm : Measurable Z := f.continuous.measurable.comp (ContinuousMap.measurable_eval _)
  have hYi : Integrable Y P := (integrable_const ‖f‖).mono' hYm.aestronglyMeasurable
    (ae_of_all _ fun p => closedGLTransitionAction_bound θ u f (p s))
  have hZi : Integrable Z P := (integrable_const ‖f‖).mono' hZm.aestronglyMeasurable
    (ae_of_all _ fun p => f.norm_coe_le_norm _)
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) hZi
    (fun _ _ _ => hYi.integrableOn) _ hYa.aestronglyMeasurable).symm
  intro A hA _
  rw [pathFiltration_eq_comap_pathPrefix] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact setIntegral_eq_of_continuous_tests (continuous_pathPrefix s).measurable hYm hZm ‖f‖
    (fun p => ⟨closedGLTransitionAction_bound θ u f (p s), f.norm_coe_le_norm _⟩)
    (fun g => (closedGLFiniteLaw_markov_test θ a s u f g).symm) B hB

/-- Every earlier-event terminal measure is the exact mixture of the
closed transition probabilities, determined first on continuous tests. -/
theorem closedGLFiniteLaw_terminal_event (θ : ℝ) (a : WPlus n) (s u : Time)
    {A : Set (Path (WPlus n))} (hA : MeasurableSet[pathFiltration s] A) :
    (((closedGLFiniteLaw θ a : Measure (Path (WPlus n))).restrict A).map (fun p => p (s+u))) =
      ((closedGLTransitionKernel θ u).comap (fun p : Path (WPlus n) => p s) (ContinuousMap.measurable_eval s)) ∘ₘ
        (closedGLFiniteLaw θ a : Measure (Path (WPlus n))).restrict A := by
  let P : Measure (Path (WPlus n)) := closedGLFiniteLaw θ a
  let κ := (closedGLTransitionKernel θ u).comap (fun p : Path (WPlus n) => p s) (ContinuousMap.measurable_eval s)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hi : Integrable f (κ ∘ₘ P.restrict A) :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun y => f.norm_coe_le_norm y)
  have he := closedGLFiniteLaw_markov_continuous θ a s u f
  have hAm : MeasurableSet A := pathFiltration.le s A hA
  have hfi : Integrable (fun p : Path (WPlus n) => f (p (s+u))) P :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  have hs : (∫ p in A, closedGLTransitionAction θ u f (p s) ∂P) = ∫ p in A, f (p (s+u)) ∂P :=
    (setIntegral_congr_ae hAm (he.mono fun p hp _ => hp)).symm.trans
      (setIntegral_condExp (pathFiltration.le s) hfi hA)
  change (∫ y, f y ∂(P.restrict A).map (fun p => p (s+u))) = ∫ y, f y ∂(κ ∘ₘ P.restrict A)
  rw [integral_map (ContinuousMap.measurable_eval (s+u)).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hi
  rw [Kernel.integral_comp hi]
  change (∫ p in A, f (p (s+u)) ∂P) = ∫ p in A, (∫ y, f y ∂closedGLTransitionKernel θ u (p s)) ∂P
  simp_rw [closedGLTransitionKernel_integral]
  exact hs.symm

/-- Full deterministic-time Markov law for every bounded Borel terminal
observable on the closed nonnegative physical carrier, including singular and tied starts. -/
theorem closedGLFiniteLaw_isMarkov (θ : ℝ) (a : WPlus n) :
    isMarkovLaw (closedGLTransitionKernel (n := n) θ) (closedGLFiniteLaw θ a) := by
  intro s u f hf hbound
  obtain ⟨C, hC⟩ := hbound
  let P : Measure (Path (WPlus n)) := closedGLFiniteLaw θ a
  let G (p : Path (WPlus n)) := ∫ y, f y ∂closedGLTransitionKernel θ u (p s)
  have hGa : StronglyMeasurable[pathFiltration s] G :=
    (hf.stronglyMeasurable.integral_kernel (κ := closedGLTransitionKernel θ u)).comp_measurable
      (pathFiltration_measurable_eval s s le_rfl)
  have hGi : Integrable G P := (integrable_const C).mono'
    (hGa.mono (pathFiltration.le s)).aestronglyMeasurable (ae_of_all _ fun p => by
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans_eq (by simp))
  have hI : Integrable (fun p : Path (WPlus n) => f (p (s+u))) P :=
    (integrable_const C).mono' (hf.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => hC (p (s+u)))
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) hI
    (fun _ _ _ => hGi.integrableOn) _ hGa.aestronglyMeasurable).symm
  intro A hA _
  let κ := (closedGLTransitionKernel θ u).comap (fun p : Path (WPlus n) => p s) (ContinuousMap.measurable_eval s)
  have hm := closedGLFiniteLaw_terminal_event θ a s u hA
  have hi : Integrable f (κ ∘ₘ P.restrict A) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  calc
    _ = ∫ y, f y ∂(κ ∘ₘ P.restrict A) := by
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      exact (Kernel.integral_comp hi).symm
    _ = ∫ y, f y ∂(P.restrict A).map (fun p => p (s+u)) := by rw [hm]
    _ = _ := integral_map (ContinuousMap.measurable_eval (s+u)).aemeasurable hf.aestronglyMeasurable

/-- Finite a.s. stopping-time Markov law on the raw canonical filtration,
including singular and tied starts. -/
theorem closedGLFiniteLaw_isStrongMarkov (θ : ℝ) (x : WPlus n) :
    isStrongMarkovLaw (closedGLTransitionKernel (n := n) θ) (closedGLFiniteLaw θ x) := by
  apply isStrongMarkovLaw_of_isMarkovLaw (closedGLFiniteLaw_isMarkov θ x) (fun _ => inferInstance)
  intro u f
  simpa only [closedGLTransitionKernel_integral] using continuous_closedGLTransitionAction θ u f

/-- Exact Chapman–Kolmogorov on every closed nonnegative finite GL row. -/
theorem closedGLTransitionKernel_comp (θ : ℝ) (s u : Time) :
    closedGLTransitionKernel (n := n) θ u ∘ₖ closedGLTransitionKernel θ s = closedGLTransitionKernel θ (s+u) := by
  ext a B hB
  have h := closedGLFiniteLaw_terminal_event θ a s u (A := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  have he := congrArg (fun μ : Measure (WPlus n) => μ B) h
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)] at he
  rw [Kernel.comp_apply' _ _ _ hB]
  change (∫⁻ z, closedGLTransitionKernel θ u z B
    ∂(closedGLFiniteLaw θ a : Measure (Path (WPlus n))).map (fun p => p s)) = _
  rw [lintegral_map ((closedGLTransitionKernel θ u).measurable_coe hB) (ContinuousMap.measurable_eval s)]
  exact he.symm

@[simp] theorem closedGLTransitionKernel_zero (θ : ℝ) :
    closedGLTransitionKernel (n := n) θ 0 = Kernel.id := by
  ext1 x
  rw [Kernel.id_apply]
  change (closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map (fun p => p 0) = Measure.dirac x
  have he : (fun p : Path (WPlus n) => p 0) =ᵐ[(closedGLFiniteLaw θ x : Measure (Path (WPlus n)))] fun _ => x :=
    closedGLFiniteLaw_start θ x
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

end GLNSpde
