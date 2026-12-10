module

public import LaguerreEvolution.Internal.EventuallyConstantOrthantVectorLimit
public import LaguerreEvolution.Internal.LaguerreCollisionCutoffFamily
public import LaguerreEvolution.Internal.LocalItoLocality
import Mathlib.Tactic

/-! Actual singular Laguerre source paths and canonical unbounded local noises
obtained by gluing the actual spatial/gap cutoff equations. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem laguerre_source_sde_of_eventually_identical_cutoffs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ S₀ κ : ℝ) (hS₀ : 0 ≤ S₀) (ξ : Ω → Fin n → ℝ)
    (hξo : ∀ᵐ ω ∂P, StrictMono (ξ ω))
    (X J : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i)
    (hX0 : ∀ k, X k 0 =ᵐ[P] ξ)
    (hJc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => J k t ω))
    (hJH : ∀ k i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))) T ∧
      (fun ω => J k T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hrec : ∀ k, ∀ᵐ ω ∂P, ∀ T i, X k T ω i = ξ ω i+
      (∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreDriftRegularization n d θ
        (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i)+J k T ω i)
    (hgood : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      0 < laguerreTraceGapSensor n (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k) (X k t ω))
    (hevent : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ K : ℕ, ∀ j, K ≤ j → ∀ k, j ≤ k →
      ∀ t ≤ (m : ℝ≥0), X j t ω = X k t ω) :
    ∃ Y W : ℝ≥0 → Ω → Fin n → ℝ,
      Y = vectorPicardGlobalLimit X ∧
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (Y 0 =ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, (∀ i, 0 ≤ Y t ω i) ∧ StrictMono (Y t ω)) ∧
      StronglyAdapted ℱ W ∧ (∀ᵐ ω ∂P, Continuous (fun t => W t ω)) ∧
      (∀ i, ∃ (hKa : StronglyAdapted ℱ (fun t ω => laguerreItoDiffusion (Y t ω i)))
        (hKc : ∀ᵐ ω ∂P, Continuous (fun t => laguerreItoDiffusion (Y t ω i))),
        (fun t ω => W t ω i) =
          continuousLocalIto (hB i) ℱ (hBa i) (hind i)
            (fun t ω => laguerreItoDiffusion (Y t ω i)) hKa hKc) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
        (fun r : ℝ => laguerreItoDrift n d θ (Y r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ T i, Y T ω i = ξ ω i+
        (∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ (Y r.toNNReal ω) i)+W T ω i) ∧
      (∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ k : ℕ, (∀ t ≤ (m : ℝ≥0), Y t ω = X k t ω) ∧
        ∀ t ≤ (m : ℝ≥0),
          (∀ i j, i ≠ j → laguerreGapScale S₀ κ k < |Y t ω i-Y t ω j|) ∧
          laguerreTrace n (Y t ω) < laguerreSpatialScale S₀ k := by
  let Y := vectorPicardGlobalLimit X
  obtain ⟨hYa,hY0,hpaths⟩ := orthant_vector_global_limit_of_eventually_constant_prefixes
    ℱ n X hXa hXc hX ξ hX0 hevent
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hpaths.mono fun _ h => h.1
  have hYn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i := hpaths.mono fun _ h => h.2.1
  have hprefix : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ k : ℕ, (∀ t ≤ (m : ℝ≥0), Y t ω = X k t ω) ∧
      ∀ t ≤ (m : ℝ≥0),
        (∀ i j, i ≠ j → laguerreGapScale S₀ κ k < |Y t ω i-Y t ω j|) ∧
        laguerreTrace n (Y t ω) < laguerreSpatialScale S₀ k := by
    filter_upwards [hpaths,hgood] with ω hp hg
    exact orthant_vector_limit_laguerre_good_prefix n S₀ κ X Y ω hp.2.2.2 hg
  have hYo : ∀ᵐ ω ∂P, ∀ t, StrictMono (Y t ω) := by
    filter_upwards [hYc,hY0,hξo,hprefix] with ω hc hz ho hp
    have hinj (t : ℝ≥0) : Function.Injective (Y t ω) := by
      obtain ⟨m,htm⟩ := exists_nat_gt t
      obtain ⟨k,_he,hg⟩ := hp m
      intro i j heq
      by_contra hij
      have hh := (hg t htm.le).1 i j hij
      rw [heq,sub_self,abs_zero] at hh
      exact (not_lt_of_ge (laguerreGapScale_pos S₀ κ k).le) hh
    apply continuous_strictMono_of_injective_paths n _ hc
    · change Y 0 ω = ξ ω at hz
      rw [hz]
      exact ho
    · exact hinj
  have hDc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => laguerreItoDrift n d θ (Y t ω) i) := by
    filter_upwards [hprefix,ae_all_iff.mpr hXc,hYn] with ω hp hc hy
    intro i
    apply continuous_of_continuous_nat_freezes
    intro m
    obtain ⟨k,he,hg⟩ := hp m
    have hR := (laguerreSpatialScale_pos S₀ hS₀ k).le
    have hδ := half_pos (laguerreGapScale_pos S₀ κ k)
    have hhalf : laguerreGapScale S₀ κ k/2 ≤ laguerreGapScale S₀ κ k := by
      linarith only [laguerreGapScale_pos S₀ κ k]
    have heq : (fun t => laguerreItoDrift n d θ (Y (min t (m : ℝ≥0)) ω) i) =
        (fun t => laguerreDriftRegularization n d θ (laguerreSpatialScale S₀ k)
          (laguerreGapScale S₀ κ k/2) (X k (min t (m : ℝ≥0)) ω) i) := by
      funext t
      rw [← he _ (min_le_right _ _)]
      exact congrFun (laguerre_drift_regularization_eq_source_of_trace_gap n d θ
        _ _ _ _ hδ le_rfl hhalf _ (hy _) (hg _ (min_le_right _ _)).2.le
        (fun i j hij => ((hg _ (min_le_right _ _)).1 i j hij).le)).symm i
    rw [heq]
    exact ((continuous_apply i).comp
      ((laguerreDriftRegularization_lipschitz n d θ _ _ hR hδ).continuous.comp (hc k))).comp
      (continuous_id.min continuous_const)
  have hYd (i) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hDc] with ω hd s t
    exact ((hd i).comp continuous_real_toNNReal).intervalIntegrable s t
  let K := fun (i : Fin n) t ω => laguerreItoDiffusion (Y t ω i)
  have hKa (i) : StronglyAdapted ℱ (K i) := fun t =>
    laguerreItoDiffusion_continuous.comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable (hYa t))
  have hKc (i) : ∀ᵐ ω ∂P, Continuous (fun t => K i t ω) :=
    hYc.mono fun _ hc => laguerreItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  let I := fun i => continuousLocalIto (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i)
  let W := fun t ω i => I i t ω
  have hIa (i) : StronglyAdapted ℱ (I i) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i)).1
  have hIc (i) : ∀ᵐ ω ∂P, Continuous (fun t => I i t ω) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i)).2.1
  have hWa : StronglyAdapted ℱ W := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.stronglyMeasurable (Measurable.of_eval fun i => (hIa i t).measurable)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [ae_all_iff.mpr hIc] with ω hc
    exact continuous_pi fun i => hc i
  have hloc (k : ℕ) (i : Fin n) : ∀ᵐ ω ∂P, ∀ T,
      (∀ s ≤ T, Y s ω = X k s ω) →
      (∀ s ≤ T, laguerreTrace n (Y s ω) ≤ laguerreSpatialScale S₀ k) →
      ∀ t ≤ T, I i t ω = J k t ω i := by
    let L := fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))
    have hLa : StronglyAdapted ℱ L := fun t =>
      (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz _).continuous).comp_stronglyMeasurable
        ((continuous_apply i).comp_stronglyMeasurable (hXa k t))
    have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) :=
      (hXc k).mono fun _ hc =>
        (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz _).continuous).comp
          ((continuous_apply i).comp hc)
    let C : ℝ≥0 := Real.toNNReal (2*Real.sqrt (laguerreSpatialScale S₀ k))
    have hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ) := by
      rw [show (C : ℝ) = 2*Real.sqrt (laguerreSpatialScale S₀ k) from Real.coe_toNNReal _ (by positivity)]
      exact Eventually.of_forall fun ω t => laguerreItoDiffusion_bound _ _
        (laguerreClip_range _ _ (laguerreSpatialScale_pos S₀ hS₀ k).le).1
        (laguerreClip_range _ _ (laguerreSpatialScale_pos S₀ hS₀ k).le).2
    have hh := continuousLocalIto_prefix_bounded_agreement (hB i) ℱ (hBa i) (hind i)
      (K i) (hKa i) (hKc i) L hLa hLc C hLb (fun t ω => J k t ω i)
      ((hJc k).mono fun _ hc => (continuous_apply i).comp hc) (hJH k i)
    filter_upwards [hh,hYn] with ω hhω hy T he ht t hT
    apply hhω T _ t hT
    intro s hs
    change laguerreItoDiffusion (Y s ω i) =
      laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k s ω i))
    rw [← he s hs,laguerreClip_eq_self _ _
      ⟨hy s i,(laguerreTrace_coordinate_le n _ (hy s) i).trans (ht s hs)⟩]
  have hsource : ∀ᵐ ω ∂P, ∀ T i, Y T ω i = ξ ω i+
      (∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ (Y r.toNNReal ω) i)+I i T ω := by
    filter_upwards [hprefix,ae_all_iff.mpr hrec,
      ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun i => hloc k i)),hYn] with ω hp hr hl hy
    intro T i
    obtain ⟨m,hTm⟩ := exists_nat_gt T
    obtain ⟨k,he,hg⟩ := hp m
    have hδ := half_pos (laguerreGapScale_pos S₀ κ k)
    have hhalf : laguerreGapScale S₀ κ k/2 ≤ laguerreGapScale S₀ κ k := by
      linarith only [laguerreGapScale_pos S₀ κ k]
    have hi : (∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreDriftRegularization n d θ
        (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ (Y r.toNNReal ω) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ (m : ℝ≥0) :=
        Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hTm.le)
      change laguerreDriftRegularization n d θ (laguerreSpatialScale S₀ k)
        (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i =
          laguerreItoDrift n d θ (Y r.toNNReal ω) i
      rw [← he r.toNNReal hrt]
      exact congrFun (laguerre_drift_regularization_eq_source_of_trace_gap n d θ
        _ _ _ _ hδ le_rfl hhalf _ (hy _) (hg _ hrt).2.le
        (fun i j hij => ((hg _ hrt).1 i j hij).le)) i
    have h := hr k T i
    rw [← he T hTm.le,hi,← hl k i m he (fun s hs => (hg s hs).2.le) T hTm.le] at h
    exact h
  refine ⟨Y,W,rfl,hYa,hYc,hY0,?_,hWa,hWc,?_,hYd,hsource,?_,hprefix⟩
  · filter_upwards [hYn,hYo] with ω hn ho t
    exact ⟨hn t,ho t⟩
  · intro i
    exact ⟨hKa i,hKc i,rfl⟩
  · exact hpaths.mono fun _ h => h.2.2.1

end LaguerreGeneral.Internal
