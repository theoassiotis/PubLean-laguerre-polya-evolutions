module

public import GLNSpde.Finite.LogSDEExponentiationScalar

/-! The physical decreasing-particle weak law obtained from a logarithmic
realization, retaining its original Brownian family. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal
namespace GLNSpde
open Draft

/-- The finite drift commutes with relabelling all particle coordinates. -/
theorem glFiniteDrift_comp_equiv (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (e : Fin n ≃ Fin n) (i : Fin n) :
    glFiniteDrift θ (fun j => x (e j)) i = glFiniteDrift θ x (e i) := by
  have hfull (x : Fin n → ℝ) (i : Fin n) : finiteInteraction 0 x i =
      ∑ j, x i * x j / (x i - x j) := by
    have h := Finset.sum_erase_add Finset.univ
      (fun j => x i * x j / (x i - x j)) (Finset.mem_univ i)
    simpa only [finiteInteraction, add_zero, sub_self, div_zero, add_zero] using h
  simp only [glFiniteDrift, hfull]
  rw [e.sum_comp (fun j => x (e i) * x j / (x (e i) - x j))]

/-- The finite logarithmic drift is continuous on the actual simple log
chamber, where every denominator is nonzero. -/
theorem continuous_glLogParticleDrift_strict (θ : ℝ) {n : ℕ} (i : Fin n) :
    Continuous (fun z : StrictY n => glLogParticleDrift θ z.val i) := by
  unfold glLogParticleDrift
  apply continuous_const.add
  apply continuous_finsetSum
  intro j hj
  apply Continuous.inv₀
  · exact (Real.continuous_exp.comp (((continuous_apply i).comp continuous_subtype_val).sub
      ((continuous_apply j).comp continuous_subtype_val))).sub continuous_const
  · intro z
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    intro he
    have hz : z.val i - z.val j = 0 := by
      apply Real.exp_injective
      simpa only [Real.exp_zero] using (sub_eq_zero.mp he)
    exact hji (z.property.injective (sub_eq_zero.mp hz)).symm

/-- Exponentiate an increasing logarithmic path into the physical decreasing
closed chamber. Every coordinate in its image is positive and simple. -/
def expReverseLogPath {n : ℕ} (p : Path (StrictY n)) : Path (WPlus n) :=
  (⟨fun z => (expReverseRow z).val,
    continuous_subtype_val.comp (positiveLogChamberHomeomorph n).continuous⟩ :
      C(StrictY n, WPlus n)).comp p

theorem measurable_expReverseLogPath (n : ℕ) :
    Measurable (expReverseLogPath (n := n)) :=
  (ContinuousMap.continuous_postcomp _).measurable

theorem isBrownianFamily_reverse {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration Time mΩ} {n : ℕ} {B : Fin n → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) : isBrownianFamily P F (fun i : Fin n => B i.rev) := by
  refine ⟨fun i : Fin n => hB.1 i.rev, iIndepFun.precomp Fin.revPerm.injective hB.2.1,
    (fun i : Fin n => hB.2.2.1 i.rev), (fun i : Fin n => hB.2.2.2.1 i.rev), ?_⟩
  intro s
  apply indep_of_indep_of_le_left (hB.2.2.2.2 s)
  exact iSup_le fun i => le_iSup_of_le i.rev le_rfl

set_option maxHeartbeats 800000 in
/-- Exponentiate a continuous adapted log realization whose drift is
integrable, including through a tied start. The physical rows carry the
original Brownian coordinates in reverse order. -/
theorem finiteGLEquation_of_integrableLogRealization
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) {n : ℕ} (θ : ℝ)
    (Z : Ω → C(Time, Fin n → ℝ)) (Y : Ω → Path (WPlus n)) (B : Fin n → Ω → Path ℝ)
    (hZ : ∀ ω t i, (Y ω t).val i = Real.exp (Z ω t i.rev))
    (hZa : ∀ t, Measurable[F t] (fun ω => Z ω t))
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : Fin n) (t : Time),
      IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (Z ω r.toNNReal) i)
        volume 0 (t : ℝ))
    (hSDE : ∀ i t, (fun ω => Z ω t i - Z ω 0 i -
      timeIntegral (fun r => glLogParticleDrift θ (Z ω r) i) t) =ᵐ[(P : Measure Ω)]
        fun ω => B i ω t - B i ω 0) :
    (∀ᵐ ω ∂(P : Measure Ω), ∀ (i : Fin n) (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).val i) volume 0 t) ∧
    (∀ i t, TendstoInMeasure (P : Measure Ω)
      (fun k => itoSum (fun u ω => (Y ω u).val i) (fun u ω => B i.rev ω u) t k) atTop
      (fun ω => (Y ω t).val i - (Y ω 0).val i -
        timeIntegral (fun u => glFiniteDrift θ (Y ω u).val i) t)) := by
  have hU (i : Fin n) : StronglyAdapted F (fun t ω => Z ω t i) := fun t =>
    ((measurable_pi_apply i).comp (hZa t)).stronglyMeasurable
  have hUc (i : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => Z ω t i) :=
    ae_of_all _ fun ω => (continuous_apply i).comp (Z ω).continuous
  have hpow (z : Fin n → ℝ) (i : Fin n) :
      glFiniteDrift θ (fun j => Real.exp (z j)) i =
        Real.exp (z i) * (glLogParticleDrift θ z i + 1 / 2) := by
    have h := glFiniteDrift_exp_div θ z i
    have he : Real.exp (z i) ≠ 0 := Real.exp_ne_zero _
    field_simp [he] at h
    nlinarith [h]
  have hphysical (ω : Ω) (t : Time) (i : Fin n) :
      glFiniteDrift θ (Y ω t).val i =
        Real.exp (Z ω t i.rev) *
          (glLogParticleDrift θ (Z ω t) i.rev + 1 / 2) := by
    have hrow : (Y ω t).val = fun j => Real.exp (Z ω t j.rev) := funext (hZ ω t)
    rw [hrow]
    exact (glFiniteDrift_comp_equiv θ (fun j => Real.exp (Z ω t j))
      ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ i).trans (hpow (Z ω t) i.rev)
  have hIntegral : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : Fin n) (t : Time),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).val i) volume 0 (t : ℝ) := by
    filter_upwards [hint] with ω hω
    intro i t
    simp_rw [hphysical]
    have he : Continuous (fun r : ℝ => Real.exp (Z ω r.toNNReal i.rev)) :=
      Real.continuous_exp.comp ((continuous_apply i.rev).comp
        ((Z ω).continuous.comp continuous_real_toNNReal))
    exact ((hω i.rev t).add intervalIntegrable_const).continuousOn_mul he.continuousOn
  have hIntegralReal : ∀ᵐ ω ∂(P : Measure Ω), ∀ i (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).val i) volume 0 t := by
    filter_upwards [hIntegral] with ω hω
    intro i t
    exact intervalIntegrable_timeExtension (g := fun r => glFiniteDrift θ (Y ω r).val i)
      (hω i) 0 t
  refine ⟨hIntegralReal, ?_⟩
  intro i T
  have ha : ∀ᵐ ω ∂(P : Measure Ω), ∀ s t,
      IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (Z ω r.toNNReal) i.rev) volume s t := by
    filter_upwards [hint] with ω hω
    exact intervalIntegrable_timeExtension
      (g := fun r => glLogParticleDrift θ (Z ω r) i.rev) (hω i.rev)
  have hUI (t : Time) : (fun ω => Z ω t i.rev - Z ω 0 i.rev -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), glLogParticleDrift θ (Z ω r.toNNReal) i.rev) =ᵐ[(P : Measure Ω)]
        fun ω => B i.rev ω t - B i.rev ω 0 := by
    simpa only [timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg] using hSDE i.rev t
  have hExp := exp_of_additiveBrownian_residual
    (U := fun t ω => Z ω t i.rev)
    (a := fun t ω => glLogParticleDrift θ (Z ω t) i.rev) (hB.2.2.1 i.rev) F
    (isBrownianFamily_stronglyAdapted hB i.rev) (isBrownianFamily_increment_indep hB i.rev)
    (hU i.rev) (hUc i.rev) ha hUI T
  have hLim := dyadicItoSum_tendstoInMeasure (hB.2.2.1 i.rev) F
    (isBrownianFamily_stronglyAdapted hB i.rev) (isBrownianFamily_increment_indep hB i.rev)
    (fun t ω => Real.exp (Z ω t i.rev))
    (fun t => Real.continuous_exp.comp_stronglyMeasurable (hU i.rev t))
    ((hUc i.rev).mono fun _ hc => Real.continuous_exp.comp hc) T
  simp only [← hZ] at hLim
  apply hLim.congr_right
  filter_upwards [hExp] with ω hω
  rw [← hω]
  simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg, hphysical, hZ]

/-- A continuous adapted realization of the exponentiated log equation
witnesses exactly the prescribed weak path-law predicate. -/
theorem solvesGLFinite_of_integrableLogRealization
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) {n : ℕ} (θ : ℝ)
    (Z : Ω → C(Time, Fin n → ℝ)) (Y : Ω → Path (WPlus n)) (B : Fin n → Ω → Path ℝ)
    (hZ : ∀ ω t i, (Y ω t).val i = Real.exp (Z ω t i.rev))
    (hY : Measurable Y)
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t))
    (hZa : ∀ t, Measurable[F t] (fun ω => Z ω t))
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hint : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : Fin n) (t : Time),
      IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (Z ω r.toNNReal) i)
        volume 0 (t : ℝ))
    (hSDE : ∀ i t, (fun ω => Z ω t i - Z ω 0 i -
      timeIntegral (fun r => glLogParticleDrift θ (Z ω r) i) t) =ᵐ[(P : Measure Ω)]
        fun ω => B i ω t - B i ω 0) :
    solvesSDE (P.map Y)
      (fun x i => x.val i) (fun x i => x.val i) (fun x i => glFiniteDrift θ x.val i) := by
  obtain ⟨hI, hDyad⟩ := finiteGLEquation_of_integrableLogRealization P F θ Z Y B hZ hZa hB hint hSDE
  refine ⟨Ω, mΩ, P, F, Y, (fun i : Fin n => B i.rev), hY, rfl, ?_, ?_,
    isBrownianFamily_reverse hB, hI, hDyad⟩
  · intro t
    rw [← BorelSpace.measurable_eq (α := WPlus n)]
    exact hYa t
  · intro i t
    exact (measurable_pi_apply i).comp (measurable_subtype_coe.comp (hYa t))

/-- Exponentiation converts the supplied increasing logarithmic realization
of (7) into its actual physical weak SDE law. -/
theorem solvesGLFinite_of_logRealization
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : ProbabilityMeasure Ω)
    (F : Filtration Time mΩ) {n : ℕ} (θ : ℝ)
    (Z : Ω → Path (StrictY n)) (B : Fin n → Ω → Path ℝ)
    (hZ : Measurable Z)
    (hZa : ∀ t, Measurable[F t] (fun ω => Z ω t))
    (hB : isBrownianFamily (P : Measure Ω) F B)
    (hSDE : ∀ i t, (fun ω => (Z ω t).val i - (Z ω 0).val i -
      timeIntegral (fun r => glLogParticleDrift θ (Z ω r).val i) t) =ᵐ[(P : Measure Ω)]
        fun ω => B i ω t - B i ω 0) :
    solvesSDE (P.map (fun ω => expReverseLogPath (Z ω)))
      (fun x i => x.val i) (fun x i => x.val i) (fun x i => glFiniteDrift θ x.val i) := by
  let U (ω : Ω) : C(Time, Fin n → ℝ) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(StrictY n, Fin n → ℝ)).comp (Z ω)
  refine solvesGLFinite_of_integrableLogRealization P F θ U _ B (fun _ _ _ => rfl)
    ((measurable_expReverseLogPath n).comp hZ) ?_ ?_ hB ?_ hSDE
  · intro t
    exact (continuous_subtype_val.comp (positiveLogChamberHomeomorph n).continuous).measurable.comp (hZa t)
  · intro t
    exact measurable_subtype_coe.comp (hZa t)
  · apply ae_of_all
    intro ω i t
    exact ((continuous_glLogParticleDrift_strict θ i).comp
      ((Z ω).continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 t

/-- The physical pushforward starts at the exponentiated and reversed log
row specified by the original realization. -/
theorem startsAt_expReverseLogPathLaw {Ω : Type} {mΩ : MeasurableSpace Ω}
    (P : ProbabilityMeasure Ω) {n : ℕ} (Z : Ω → Path (StrictY n)) (hZ : Measurable Z)
    (z : StrictY n) (hstart : ∀ᵐ ω ∂(P : Measure Ω), Z ω 0 = z) :
    startsAt (P.map (fun ω => expReverseLogPath (Z ω))) (expReverseRow z).val := by
  have hY := (measurable_expReverseLogPath n).comp hZ
  rw [startsAt, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hY.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
  filter_upwards [hstart] with ω hω
  change (expReverseRow (Z ω 0)).val = (expReverseRow z).val
  rw [hω]

end GLNSpde
