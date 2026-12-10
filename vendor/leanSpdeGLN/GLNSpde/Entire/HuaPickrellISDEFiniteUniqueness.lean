import GLNSpde.Entire.HuaPickrellISDEFinite
import GLNSpde.Finite.HPPolynomialItoOccupation
import GLNSpde.Finite.LogSDEExponentiation

/-! Compare an arbitrary receiving Cauchy weak law on its own Brownian basis
with the checked native strong solution. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace LaguerreGeneral.Internal
open scoped Topology NNReal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

private theorem iUnion_Ioc_nat_eq_Ioi : (⋃ k : ℕ, Ioc (0 : ℝ) (k : ℝ)) = Ioi 0 := by
  ext r
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, hk, -⟩
    exact hk
  · intro hr
    obtain ⟨k,hk⟩ := exists_nat_ge r
    exact ⟨k,hr,hk⟩

set_option maxHeartbeats 1200000 in
/-- Any weak law of the finite receiving Cauchy equation equals the actual
native canonical law, including tied starting rows. -/
theorem huaPickrellISDEFinitePointLaw_unique (s : ℂ) (n : ℕ) (a : W (n+1))
    (ν : PathLaw (W (n+1))) (hstart : startsAt ν a)
    (hSDE : solvesSDE ν (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
      (fun y i => hpFiniteDrift s y.1 i)) : ν = huaPickrellISDEFinitePointLaw s n a := by
  obtain ⟨Ω,m,P,F,X,B,hX,hXlaw,hXa,_,hB,hInt,hXI⟩ := hSDE
  let : MeasurableSpace Ω := m
  let μ : Measure Ω := P
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P : Measure Ω))
  let V : Process Ω (Fin (n+1) → ℝ) := fun t ω => (X ω t).val
  have hXa' (t : Time) : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := W (n+1))]
    exact hXa t
  have hVa : StronglyAdapted F V := fun t =>
    (measurable_subtype_coe.comp (hXa' t)).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (X ω).continuous
  have hInt' (i : Fin (n+1)) : ∀ᵐ ω ∂μ, ∀ p q : ℝ,
      IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (V r.toNNReal ω) i) volume p q := by
    filter_upwards [hInt] with ω hω p q
    exact (hω i p).symm.trans (hω i q)
  have hTies (T : Time) : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      Function.Injective (V r.toNNReal ω) :=
    finiteHP_ties_time_null hB s V hVa hVc hInt'
      (hpSDE_canonical_residual s V hB hVa hVc hXI) T
  let C (i : Fin (n+1)) := B i.rev
  have hC : isBrownianFamily μ F C := isBrownianFamily_reverse hB
  let D := huaPickrellBasisOfBrownianFamily hC
  let Y : Process Ω (HuaPickrell.Chamber (n+1)) := fun t ω => huaPickrellChamberOfW (X ω t)
  have hStart : ∀ᵐ ω ∂μ, X ω 0 = a := by
    rw [startsAt, ← hXlaw] at hstart
    exact ae_of_ae_map hX.aemeasurable hstart
  have hYa : StronglyAdapted D.filtration Y := fun t =>
    ((huaPickrellChamberHomeomorph (n+1)).symm.continuous.measurable.comp (hXa' t)).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) := ae_of_all _ fun ω =>
    (huaPickrellChamberHomeomorph (n+1)).symm.continuous.comp (X ω).continuous
  let A (i : Fin (n+1)) : Process Ω ℝ := fun t ω => HuaPickrell.sigma ((Y t ω).val i)
  have hσ (i : Fin (n+1)) (t : Time) (ω : Ω) :
      A i t ω = hpFiniteDiffusion (V t ω) i.rev := by
    change HuaPickrell.sigma ((X ω t).val i.rev) = hpFiniteDiffusion (X ω t).val i.rev
    simp [hpFiniteDiffusion, HuaPickrell.sigma, HuaPickrell.a, add_comm]
  have hσeq (i : Fin (n+1)) : A i = fun t ω => hpFiniteDiffusion (V t ω) i.rev :=
    funext fun t => funext fun ω => hσ i t ω
  have hAa (i : Fin (n+1)) : StronglyAdapted D.filtration (A i) := by
    rw [hσeq]
    exact fun t => (continuous_apply i.rev).comp_stronglyMeasurable (hp_noise_adapted hVa t)
  have hAc (i : Fin (n+1)) : ∀ᵐ ω ∂μ, Continuous (fun t => A i t ω) := by
    rw [hσeq]
    exact (hp_noise_continuous hVc).mono fun ω h => (continuous_apply i.rev).comp h
  let I (i : Fin (n+1)) :=
    continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
      (D.coordinateIncrementIndependent i) (A i) (hAa i) (hAc i)
  have hID (i : Fin (n+1)) (T : Time) :
      (fun ω => V T ω i.rev - V 0 ω i.rev -
        timeIntegral (fun t => hpFiniteDrift s (V t ω) i.rev) T) =ᵐ[μ] I i T := by
    have hi : TendstoInMeasure μ (fun k => itoSum (A i) (D.B i) T k) atTop
        (fun ω => V T ω i.rev - V 0 ω i.rev -
          timeIntegral (fun t => hpFiniteDrift s (V t ω) i.rev) T) := by
      rw [hσeq]
      exact hXI i.rev T
    exact dyadicItoSum_ae_eq_continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
      (D.coordinateIncrementIndependent i) (A i) (hAa i) (hAc i) T hi
  have hStrict : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      HuaPickrell.Strict (Y r.toNNReal ω) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ => hTies (k : Time)] with ω hω
    rw [← iUnion_Ioc_nat_eq_Ioi, ae_restrict_iUnion_iff]
    intro k
    filter_upwards [hω k] with r hr
    exact (Y r.toNNReal ω).property.strictMono_of_injective (hr.comp Fin.rev_injective)
  have hDrift (ω : Ω)
      (hω : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), HuaPickrell.Strict (Y r.toNNReal ω))
      (i : Fin (n+1)) (T : Time) :
      (fun r : ℝ => HuaPickrell.particleDrift s (n+1) i (Y r.toNNReal ω))
        =ᵐ[volume.restrict (Ioc (0 : ℝ) (T : ℝ))]
          fun r => hpFiniteDrift s (V r.toNNReal ω) i.rev := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hω] with r hr
    rw [huaPickrell_particleDrift_eq s _ hr]
    exact hpFiniteDrift_reverse s (V r.toNNReal ω) i
  have hNativeInt : ∀ᵐ ω ∂μ, ∀ (T : ℝ) (i : Fin (n+1)), IntervalIntegrable
      (fun r : ℝ => HuaPickrell.particleDrift s (n+1) i (Y r.toNNReal ω)) volume 0 T := by
    filter_upwards [hInt,hStrict] with ω hi hs
    intro T i
    apply intervalIntegrable_timeExtension (g := fun t => HuaPickrell.particleDrift s (n+1) i (Y t ω)) _ 0 T
    intro q
    apply (hi i.rev q).congr_ae
    simpa only [uIoc_of_le q.coe_nonneg] using (hDrift ω hs i q).symm
  have hEquation : ∀ᵐ ω ∂μ, ∀ (T : Time) (i : Fin (n+1)),
      (Y T ω).val i = (huaPickrellChamberOfW a).val i + I i T ω +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), HuaPickrell.particleDrift s (n+1) i (Y r.toNNReal ω) := by
    let q := denseSeq Time
    have hId := ae_all_iff.mpr fun i => ae_all_iff.mpr fun k : ℕ => hID i (q k)
    have hIc := ae_all_iff.mpr fun i => (continuousLocalIto_spec (D.brownian i)
      D.filtration (D.adapted i) (D.coordinateIncrementIndependent i) (A i) (hAa i) (hAc i)).2.1
    filter_upwards [hStart,hVc,ae_all_iff.mpr hInt',hStrict,hId,hIc] with ω h0 hvc hint hs hid hic
    intro T i
    let J (t : Time) := timeIntegral (fun r => hpFiniteDrift s (V r ω) i.rev) t
    have hJ : Continuous J :=
      (intervalIntegral.continuous_primitive (hint i.rev) 0).comp NNReal.continuous_coe
    have hL : Continuous (fun t => V t ω i.rev - V 0 ω i.rev - J t) :=
      (((continuous_apply i.rev).comp hvc).sub continuous_const).sub hJ
    have he := congrFun ((denseRange_denseSeq Time).equalizer hL (hic i) (funext (hid i))) T
    have hJi : J T = ∫ r in Ioc (0 : ℝ) (T : ℝ),
        HuaPickrell.particleDrift s (n+1) i (Y r.toNNReal ω) := by
      change timeIntegral (fun r => hpFiniteDrift s (V r ω) i.rev) T = _
      rw [timeIntegral,intervalIntegral.integral_of_le T.coe_nonneg]
      exact integral_congr_ae (hDrift ω hs i T).symm
    change V T ω i.rev = a.val i.rev + I i T ω + _
    change V T ω i.rev - V 0 ω i.rev - J T = _ at he
    have h0i : V 0 ω i.rev = a.val i.rev := congrArg (fun x : W (n+1) => x.val i.rev) h0
    rw [← hJi]
    linarith only [he,h0i]
  have hNative : HuaPickrell.IsHPSolution s D (huaPickrellChamberOfW a) Y := by
    refine ⟨⟨hStart.mono (fun _ => congrArg huaPickrellChamberOfW), hYa,hYc,hAa,hAc,hNativeInt,?_⟩,hStrict⟩
    exact hEquation
  obtain ⟨Z,hZ,_⟩ := HuaPickrell.realizes_hpMarkovSemigroup.{0} s (n+1)
    (Nat.succ_pos n) Ω μ D (huaPickrellChamberOfW a)
  have hEq := HuaPickrell.isHPSolution_pathwise_unique D hZ.1 hNative
  have hMap : ISDE.huaPickrellFinitePathKernel s n (signedISDERowHomeomorph (n+1) a) = μ.map X := by
    apply ISDE.huaPickrellFinitePathKernel_eq_map_solution D
      (signedISDERowHomeomorph (n+1) a) hZ
    filter_upwards [hEq] with ω hω t
    rw [hω t]
    apply Subtype.ext
    funext i
    change (X ω t).val i = (X ω t).val i.rev.rev
    rw [Fin.rev_rev]
  apply ProbabilityMeasure.toMeasure_injective
  exact hXlaw.symm.trans hMap.symm

/-- Every receiving finite weak law is precisely the actual native Cauchy
family, for all complex parameters and all closed finite rows. -/
theorem huaPickrellISDEFinitePointLaw_specifiesFiniteLaws (s : ℂ) :
    specifiesFiniteLaws (fun x => x.1) (fun x => hpFiniteDrift s x.1)
      (fun x => hpFiniteDiffusion x.1) (huaPickrellISDEFinitePointLaw s) := by
  intro n a ν
  constructor
  · rintro ⟨hstart,hSDE⟩
    exact huaPickrellISDEFinitePointLaw_unique s n a ν hstart hSDE
  · rintro rfl
    exact huaPickrellISDEFinitePointLaw_solvesSDE s n a

end GLNSpde
