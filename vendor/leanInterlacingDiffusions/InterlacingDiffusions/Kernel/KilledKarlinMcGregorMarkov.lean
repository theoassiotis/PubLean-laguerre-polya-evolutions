module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregor
public import Mathlib.Topology.Algebra.Support

/-! Deterministic-time Markov and joint Feller inputs yield the actual bounded
collision stopping identity. Optional sampling uses the checked countable
upward-grid approximations; no strong-Markov hypothesis is used here.
Joint continuity includes remaining time zero and is an explicit prerequisite. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open LaguerreGeneral.Internal
open scoped NNReal BigOperators ProbabilityTheory Topology

namespace InterlacingDiffusions

/-- A coordinate permutation as an actual homeomorphism of the real product. -/
def coordinateHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toEquiv := (coordinatePerm σ).toEquiv
  continuous_toFun := by change Continuous (fun y : Fin n → ℝ => y ∘ σ); fun_prop
  continuous_invFun := by change Continuous (fun y : Fin n → ℝ => y ∘ σ.symm); fun_prop

/-- For a continuous test supported inside the chamber, the actual alternating
extension is continuous across the collision faces as well. -/
theorem continuous_chamberAlternatingExtension_of_support {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (hsupport : Function.support f ⊆ strictChamber n) :
    Continuous (chamberAlternatingExtension f) := by
  classical
  unfold chamberAlternatingExtension
  rw [indicator_eq_self.mpr hsupport]
  exact continuous_finsetSum _ (fun σ _ => continuous_const.mul
    (hf.comp (coordinateHomeomorph σ).continuous))

/-- Compact support of the chamber test gives actual compact support of its
finite alternating extension. -/
theorem hasCompactSupport_chamberAlternatingExtension_of_support {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f)
    (hsupport : Function.support f ⊆ strictChamber n) :
    HasCompactSupport (chamberAlternatingExtension f) := by
  classical
  unfold chamberAlternatingExtension
  rw [indicator_eq_self.mpr hsupport]
  have hterm (σ : Equiv.Perm (Fin n)) :
      HasCompactSupport (fun y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * f (y ∘ σ)) :=
    (hf.comp_homeomorph (coordinateHomeomorph σ)).mul_left
  have hsum := HasCompactSupport.finset_sum (s := Finset.univ) (fun σ _ => hterm σ)
  convert hsum using 1
  ext y
  simp only [Finset.sum_apply]

/-- The actual independent scalar transition action on a terminal test. -/
def independentTransitionAction {E : Type*} [MeasurableSpace E] {n : ℕ}
    (q : ℝ≥0 → E → Measure E) (t : ℝ≥0) (F : (Fin n → E) → ℝ)
    (z : Fin n → E) : ℝ := ∫ y, F y ∂Measure.pi (fun i => q t (z i))

private theorem pi_dirac_scalar {E : Type*} [MeasurableSpace E] {n : ℕ}
    (z : Fin n → E) : Measure.pi (fun i => Measure.dirac (z i)) = Measure.dirac z := by
  classical
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Measure.dirac_apply' _ (hs _)]
  simp only [Set.indicator, Pi.one_apply, mem_univ_pi, Fintype.prod_boole]
  split_ifs <;> rfl

/-- At time zero the product action is the literal terminal test. -/
theorem independentTransitionAction_zero {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {n : ℕ} (q : ℝ≥0 → E → Measure E)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (F : (Fin n → E) → ℝ) (z : Fin n → E) :
    independentTransitionAction q 0 F z = F z := by
  unfold independentTransitionAction
  simp_rw [hzero]
  rw [pi_dirac_scalar, integral_dirac]

/-- The backward transition process is frozen after its deterministic terminal
horizon, using the actual zero-time product transition. -/
def backwardIndependentTransition {n : ℕ} (q : ℝ≥0 → ℝ → Measure ℝ)
    (T : ℝ≥0) (F : (Fin n → ℝ) → ℝ) {Ω : Type*}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  independentTransitionAction q (T - min s T) F (X (min s T) ω)

/-- A deterministic-time terminal Markov identity and genuine joint Feller
continuity produce a true continuous backward martingale. This is not an
assumption about any stopped law. -/
theorem backwardIndependentTransition_martingale {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (q : ℝ≥0 → ℝ → Measure ℝ) (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a)
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F)
    (B : ℝ) (hbound : ∀ y, ‖F y‖ ≤ B)
    (hjoint : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q rz.1 F rz.2))
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => F (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction q (T - s) F (X s ω)) :
    Martingale (backwardIndependentTransition q T F X) ℱ P := by
  have hFi : Integrable (fun ω => F (X T ω)) P :=
    (integrable_const B).mono'
      ((hF.comp_stronglyMeasurable (hXa T)).mono (ℱ.le T)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => hbound _)
  have hMa : StronglyAdapted ℱ (backwardIndependentTransition q T F X) := by
    intro s
    have hact : Continuous (independentTransitionAction q (T - min s T) F) :=
      hjoint.comp (continuous_const.prodMk continuous_id)
    exact hact.comp_stronglyMeasurable ((hXa (min s T)).mono (ℱ.mono (min_le_left _ _)))
  apply (martingale_condExp (fun ω => F (X T ω)) ℱ P).congr hMa
  intro s
  by_cases hs : s ≤ T
  · change P[fun ω => F (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T - min s T) F (X (min s T) ω)
    simpa only [min_eq_left hs] using hmarkov s hs
  · have hTs : T ≤ s := le_of_not_ge hs
    have hm : StronglyMeasurable[ℱ s] (fun ω => F (X T ω)) :=
      (hF.comp_stronglyMeasurable (hXa T)).mono (ℱ.mono hTs)
    rw [condExp_of_stronglyMeasurable (ℱ.le s) hm hFi]
    apply Filter.Eventually.of_forall
    intro ω
    simp only [backwardIndependentTransition, min_eq_right hTs, tsub_self,
      independentTransitionAction_zero q hzero]

/-- Actual continuous product paths and joint transition continuity give
common-time continuity of the backward transition martingale. -/
theorem backwardIndependentTransition_continuous {Ω : Type*} {n : ℕ}
    (q : ℝ≥0 → ℝ → Measure ℝ) (T : ℝ≥0) (F : (Fin n → ℝ) → ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hjoint : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q rz.1 F rz.2))
    (ω : Ω) (hc : Continuous (fun s => X s ω)) :
    Continuous (fun s => backwardIndependentTransition q T F X s ω) := by
  exact hjoint.comp ((continuous_const.sub (continuous_id.min continuous_const)).prodMk
    (hc.comp (continuous_id.min continuous_const)))

/-- The actual bounded random-time backward expectation follows from the
deterministic-time Markov identity by checked countable stopping approximation.
The joint Feller hypothesis is explicitly required down to remaining time zero. -/
theorem independentTransitionAction_bounded_stopping_mean {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a)
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F)
    (B : ℝ) (hbound : ∀ y, ‖F y‖ ≤ B)
    (hjoint : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q rz.1 F rz.2))
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => F (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction q (T - s) F (X s ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρT : ∀ ω, ρ ω ≤ T) :
    Integrable (fun ω => independentTransitionAction q (T - ρ ω) F (X (ρ ω) ω)) P ∧
      (∫ ω, independentTransitionAction q (T - ρ ω) F (X (ρ ω) ω) ∂P) =
        ∫ ω, F (X T ω) ∂P := by
  have hm := backwardIndependentTransition_martingale P ℱ X hXa q T hzero F hF B hbound hjoint hmarkov
  have hmc : ∀ᵐ ω ∂P, Continuous (fun s => backwardIndependentTransition q T F X s ω) :=
    hc.mono fun ω hω => backwardIndependentTransition_continuous q T F X hjoint ω hω
  obtain ⟨hi, _, he⟩ := continuous_martingale_bounded_stopping_mean ℱ _ hm hmc ρ hρ T hρT
  have he0 : (∫ ω, backwardIndependentTransition q T F X 0 ω ∂P) =
      ∫ ω, F (X T ω) ∂P := by
    have h0 := hmarkov 0 bot_le
    calc
      _ = ∫ ω, P[fun ω => F (X T ω) | ℱ 0] ω ∂P := by
        apply integral_congr_ae
        filter_upwards [h0] with ω hω
        simpa only [backwardIndependentTransition, zero_min, tsub_zero] using hω.symm
      _ = _ := integral_condExp (ℱ.le 0)
  have hval : (fun ω => backwardIndependentTransition q T F X (ρ ω) ω) =
      (fun ω => independentTransitionAction q (T - ρ ω) F (X (ρ ω) ω)) := by
    funext ω
    simp only [backwardIndependentTransition, min_eq_left (hρT ω)]
  exact ⟨hval ▸ hi, (congrArg (fun G => ∫ ω, G ω ∂P) hval).symm.trans (he.trans he0)⟩

/-- On the actual no-collision event the capped clock equals its deterministic
horizon; this is proved from closed-hit attainment. -/
theorem cappedCollisionTime_eq_terminal_of_no_collision {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (hC : ω ∉ collisionEvent X T) :
    cappedCollisionTime X T ω = T := by
  apply le_antisymm (cappedCollisionTime_le X T ω)
  by_contra! hlt
  have hhit : ¬ Function.Injective (X (cappedCollisionTime X T ω) ω) :=
    (collisionSensor_nonpos_iff _).mp
      (boundedClosedExitTime_touch _ T ω (continuous_collisionSensor.comp hc) hlt)
  exact hC ⟨_, cappedCollisionTime_le X T ω, hhit⟩

/-- Deterministic Markov and genuine joint Feller inputs identify the actual
collision-killed test expectation. The random-time equality is proved by
optional sampling at the actual closed collision clock, not assumed through a
strong-Markov or killed-law premise. Tests supported inside the chamber have
continuous alternating extensions, including on all collision faces. -/
theorem killed_terminal_integral_eq_alternating_of_markov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hfcompact : HasCompactSupport f)
    (hfsupport : Function.support f ⊆ strictChamber n)
    (hjoint : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q rz.1 (chamberAlternatingExtension f) rz.2))
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction q (T - s) (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ ω, chamberAlternatingExtension f (X T ω) ∂P := by
  let A := chamberAlternatingExtension f
  have hA : Continuous A := continuous_chamberAlternatingExtension_of_support f hf hfsupport
  have hAc : HasCompactSupport A :=
    hasCompactSupport_chamberAlternatingExtension_of_support f hfcompact hfsupport
  obtain ⟨B, hB⟩ := hAc.exists_bound_of_continuous hA
  have hclock := cappedCollisionTime_isStoppingTime ℱ X hXa hc T
  obtain ⟨_, he⟩ := independentTransitionAction_bounded_stopping_mean P ℱ X hXa
    (Filter.Eventually.of_forall hc) q T hzero A hA B hB hjoint hmarkov
    (cappedCollisionTime X T) hclock (cappedCollisionTime_le X T)
  have hC : MeasurableSet (collisionEvent X T) :=
    ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hc T)
  have hval : (fun ω => independentTransitionAction q (T - cappedCollisionTime X T ω)
      A (X (cappedCollisionTime X T ω) ω)) =ᵐ[P]
      (collisionEvent X T)ᶜ.indicator (fun ω => f (X T ω)) := by
    filter_upwards [hinit] with ω hω0
    by_cases hωC : ω ∈ collisionEvent X T
    · rw [indicator_of_notMem (show ω ∉ (collisionEvent X T)ᶜ from not_not_intro hωC)]
      exact integral_chamberAlternatingExtension_product_eq_zero _ f
        (not_injective_at_cappedCollisionTime X T ω (hc ω) hωC)
    · rw [indicator_of_mem (show ω ∈ (collisionEvent X T)ᶜ from hωC)]
      rw [cappedCollisionTime_eq_terminal_of_no_collision X T ω (hc ω) hωC,
        tsub_self, independentTransitionAction_zero q hzero]
      apply chamberAlternatingExtension_eq
      exact strictMono_of_no_collision (fun s => X s ω) (hc ω) (hω0.symm ▸ hx) T (by
        intro s hs
        by_contra hn
        exact hωC ⟨s, hs, hn⟩)
  rw [← integral_indicator hC.compl, ← integral_congr_ae hval]
  exact he

/-- The collision-killed determinant test formula from deterministic-time
Markov, a genuine joint Feller premise, actual independent scalar density laws,
and continuous product paths. The stopped product-transition identity is no
longer a hypothesis. The Feller premise includes remaining time zero; tests
are continuous and compactly supported inside the strict chamber. -/
theorem killed_terminal_integral_eq_determinant_of_markov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, q T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hfcompact : HasCompactSupport f)
    (hfsupport : Function.support f ⊆ strictChamber n)
    (hjoint : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q rz.1 (chamberAlternatingExtension f) rz.2))
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction q (T - s) (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ y in strictChamber n, determinantKernel p x y * f y
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hY (i : Fin n) : AEMeasurable (fun ω => X T ω i) P :=
    ((measurable_pi_apply i).comp hXT).aemeasurable
  have hd (i : Fin n) : P.map (fun ω => X T ω i) =
      μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)) :=
    (hmarg i).trans (hdensity i)
  have hpi (i : Fin n) : Integrable (p (x i)) μ := by
    have : IsProbabilityMeasure (μ.withDensity (fun a => ENNReal.ofReal (p (x i) a))) := by
      rw [← hd i]
      infer_instance
    exact integrable_scalarDensity_of_finite μ _ (hp i) (hpos i)
  obtain ⟨B, hbound⟩ := hfcompact.exists_bound_of_continuous hf
  have hB : 0 ≤ B := (norm_nonneg (f (fun _ => 0))).trans (hbound _)
  calc
    _ = ∫ ω, chamberAlternatingExtension f (X T ω) ∂P :=
      killed_terminal_integral_eq_alternating_of_markov P ℱ X hXa hc q T hzero x hx hinit
        f hf hfcompact hfsupport hjoint hmarkov
    _ = ∫ y, (∏ i, p (x i) (y i)) * chamberAlternatingExtension f y
        ∂Measure.pi (fun _ : Fin n => μ) :=
      independent_terminal_integral_productDensity P (X T) μ (fun i => p (x i))
        hp hpos hY hind hd _ (measurable_chamberAlternatingExtension hf.measurable)
    _ = _ := integral_scalarProduct_mul_chamberAlternatingExtension μ p x f
      (fun σ => integrable_scalarProduct_chamberTest μ (fun i => p (x (σ i)))
        (fun i => hpi (σ i)) f hf.measurable B hB hbound)

end InterlacingDiffusions
