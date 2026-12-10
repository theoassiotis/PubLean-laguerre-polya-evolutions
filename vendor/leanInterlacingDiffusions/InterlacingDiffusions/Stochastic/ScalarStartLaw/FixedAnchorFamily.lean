module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorStability

/-! Genuine compact scalar prefixes with probabilistically continuous
uncut source paths on a common Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- The same deterministic scale anchor, noise retraction and inverse extension
serve all initial points. This construction needs only (R) on the enclosing
open interval. The time cap and the exit used by each prefix are literal. -/
theorem exists_fixedAnchor_scalarStoppedFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l u C c : ℝ) (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0 < T) :
    ∃ S : ∀ x : Ioo l u, ScalarStoppedPrefixSDE P B hB ℱ hBa hind
        (fun z => Real.sqrt (2*a z)) b l u x.val T,
      (∃ N : Ioo l u → ℝ≥0, ∀ x, ∀ᵐ ω ∂P, ∀ t, ‖(S x).noise t ω‖ ≤ (N x : ℝ)) ∧
      ∀ (xs : ℕ → Ioo l u) (x : Ioo l u), Tendsto xs atTop (𝓝 x) → ∀ t,
        TendstoInMeasure P (fun n => (S (xs n)).path t) atTop ((S x).path t) := by
  obtain ⟨M⟩ := exists_regular_scale_model R A C c (hAl.trans (hlu.trans huC)) hI hc
  let Z (y : ℝ) := (exists_global_scalar_bounded hB ℱ hBa hind hnull
    M.noise M.L M.D M.lip M.bound y).some
  let s := scalarScalePrimitive a b c 1
  have hF (x : Ioo l u) := M.toStoppedAtAnchor R A l x.val u C c hc
    hAl x.property.1 x.property.2 huC hI T hT (Z (s x.val))
  choose S hPath hClock N hN using hF
  refine ⟨S,⟨N,hN⟩,?_⟩
  intro xs x hx t
  have hInside : Ioo l u ⊆ I := fun y hy =>
    hI ⟨(hAl.trans hy.1).le,(hy.2.trans huC).le⟩
  have hScaled : Continuous (fun y : Ioo l u => s y.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((R.scalePrimitive_contDiffOn hc 1).continuousOn.mono hInside)
  have hProb := globalScalarSolutions_tendstoInMeasure_of_start M.lip Z
    ((hScaled.tendsto x).comp hx) t
  let K : ℝ≥0 := M.C₁ + 1
  have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
  have hLip : LipschitzWith K M.inverse := by
    apply lipschitzWith_of_nnnorm_deriv_le (M.smooth.differentiable (by norm_num))
    intro y
    have h : ‖deriv M.inverse y‖₊ ≤ M.C₁ := by exact_mod_cast M.first_bound y
    exact h.trans le_self_add
  simp_rw [hPath]
  rw [tendstoInMeasure_iff_dist] at hProb ⊢
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hProb (ε / K) (div_pos hε hK)) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  apply (div_le_iff₀ hK).mpr
  rw [mul_comm]
  exact hω.trans (hLip.dist_le_mul _ _)

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
