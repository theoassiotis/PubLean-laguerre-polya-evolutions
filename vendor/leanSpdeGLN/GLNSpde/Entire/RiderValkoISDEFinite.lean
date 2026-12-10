import GLNSpde.Entire.RiderValkoISDESDE

/-! The actual native raw finite Rider–Valkó law satisfies the receiving
weak equation. Full-future Brownian independence is supplied by the receiving
basis and retained on a conull trace; it is not inferred from native weak-law
increment fields. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 300000

namespace GLNSpde
open Draft

private theorem measurable_rvNativeItoSum {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (V : Ω → Path (WPlus n)) (hV : Measurable V)
    (B : Fin n → Ω → Path ℝ) (hB : ∀ i, Measurable (B i))
    (i : Fin n) (T : Time) (k : ℕ) :
    Measurable (itoSum (fun t ω => rvItoDiffusion (V ω t).val i) (fun t ω => B i ω t) T k) := by
  unfold itoSum
  apply Finset.measurable_sum
  intro j _
  have hv (t : Time) : Measurable (fun ω => rvItoDiffusion (V ω t).val i) :=
    ((continuous_apply i).comp continuous_subtype_val).measurable.comp
      ((ContinuousMap.measurable_eval t).comp hV)
  have hb (t : Time) : Measurable (fun ω => B i ω t) :=
    (ContinuousMap.measurable_eval t).comp (hB i)
  exact (hv _).mul ((hb _).sub (hb _))

/-- Bundle a native trajectory on a receiving full Brownian family into the
exact raw weak law, retaining equality of the entire continuous path measure. -/
theorem riderValko_weakLaw_of_native_trajectory
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (B : Fin n → Ω → Path ℝ)
    (hB : isBrownianFamily P F B) (ν : ℝ) (x : WPlus n)
    (S : ISDE.Finite.ClosedParticleSolution (riderValkoSourceBasis hB) ν x)
    (V : Ω → Path (WPlus n)) (hV : Measurable V)
    (hVS : ∀ᵐ ω ∂P, ∀ t, (V ω t).val = S.X t ω) :
    ∃ μ : PathLaw (WPlus n), startsAt μ x ∧
      solvesSDE μ (fun y i => y.val i) (fun y i => rvItoDiffusion y.val i)
        (fun y i => rvFiniteDrift ν y.val i) ∧ (μ : Measure (Path (WPlus n))) = P.map V := by
  obtain ⟨hInt,hDyad⟩ := riderValko_native_trajectory_dyadic F B hB ν x S
  have hRawInt : ∀ᵐ ω ∂P, ∀ i s t, IntervalIntegrable
      (fun r : ℝ => rvFiniteDrift ν (V ω r.toNNReal).val i) volume s t := by
    filter_upwards [hInt,hVS] with ω hi he i s t
    simpa only [he] using hi i s t
  have hRawDyad (i : Fin n) (T : Time) : TendstoInMeasure P
      (fun k => itoSum (fun t ω => rvItoDiffusion (V ω t).val i) (fun t ω => B i ω t) T k) atTop
      (fun ω => (V ω T).val i-(V ω 0).val i-
        timeIntegral (fun t => rvFiniteDrift ν (V ω t).val i) T) := by
    apply (hDyad i T).congr
    · intro k
      filter_upwards [hVS] with ω he
      simp only [itoSum,rvItoDiffusion,he]
    · filter_upwards [hVS] with ω he
      simp only [he]
  obtain ⟨G,hG,hfull,hprops⟩ := exists_measurable_full_set hVS
  let Q : Measure G := P.comap Subtype.val
  haveI : IsProbabilityMeasure Q := fullMeasureTrace_probability G hG hfull
  have hMP : MeasurePreserving (Subtype.val : G → Ω) Q P := fullMeasureTrace_inclusion P G hG hfull
  let Ft := traceFiltration F G
  let C : Fin n → G → Path ℝ := fun i ω => B i ω.val
  have hC : isBrownianFamily Q Ft C := isBrownianFamily_trace hB G hG hfull
  let Y : G → Path (WPlus n) := fun ω => V ω.val
  have hY : Measurable Y := hV.comp measurable_subtype_coe
  have hYa (t : Time) : Measurable[Ft t] (fun ω => Y ω t) := by
    have hc : Measurable[Ft t] (fun ω : G => (Y ω t).val) := by
      have hm : Measurable[Ft t] (fun ω : G => S.X t ω.val) :=
        (S.adapted t).measurable.comp (comap_measurable (Subtype.val : G → Ω))
      have heq : (fun ω : G => (Y ω t).val) = (fun ω : G => S.X t ω.val) :=
        funext fun ω => hprops ω ω.property t
      rw [heq]
      exact hm
    exact hc.subtype_mk
  let μ : PathLaw (WPlus n) := Q.toProbabilityMeasure.map Y
  refine ⟨μ,?_,?_,?_⟩
  · change ∀ᵐ p ∂Q.map Y, p 0 = x
    rw [ae_map_iff hY.aemeasurable]
    · have hs : ∀ᵐ ω ∂P, V ω 0 = x := by
        filter_upwards [hVS,S.initial] with ω he hi
        exact Subtype.ext ((he 0).trans hi)
      exact hMP.quasiMeasurePreserving.ae hs
    · exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  · refine ⟨G,inferInstance,Q.toProbabilityMeasure,Ft,Y,C,hY,rfl,?_,?_,hC,?_,?_⟩
    · intro t
      rw [← BorelSpace.measurable_eq (α := WPlus n)]
      exact hYa t
    · intro i t
      exact ((continuous_apply i).comp continuous_subtype_val).measurable.comp (hYa t)
    · exact (hMP.quasiMeasurePreserving.ae hRawInt).mono fun _ hi i T => hi i 0 T
    · intro i T
      have hmesh (k : ℕ) := measurable_rvNativeItoSum V hV B hB.1 i T k
      have hp := matrix_tendstoInMeasure_pullback (Subtype.val : G → Ω) hMP
        (fun k => itoSum (fun t ω => rvItoDiffusion (V ω t).val i) (fun t ω => B i ω t) T k)
        (fun ω => (V ω T).val i-(V ω 0).val i-
          timeIntegral (fun t => rvFiniteDrift ν (V ω t).val i) T)
        (fun k => (hmesh k).aestronglyMeasurable) (hRawDyad i T)
      exact hp
  · change Q.map (V ∘ Subtype.val) = P.map V
    rw [← Measure.map_map hV measurable_subtype_coe,hMP.map_eq]

/-- Actual native finite physical laws supply the exact raw finite weak
input of the receiving limiting SPDE, at every closed finite start. -/
theorem riderValkoISDEFiniteLaw_solvesSDE (ν : ℝ) {n : ℕ} (x : WPlus n) :
    solvesSDE (riderValkoISDEFiniteLaw ν x)
      (fun y i => y.val i) (fun y i => rvItoDiffusion y.val i)
      (fun y i => rvFiniteDrift ν y.val i) := by
  let Ω := ConstructedLogBrownianSpace n
  let P : Measure Ω := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let B := LogBrownianDrivers n
  have hB : isBrownianFamily P F B := logBrownianFamily n
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (constructedLogBrownianMeasure n))
  have hInd : iIndepFun (fun i ω t => B i ω t) P := hB.2.1.comp
    (fun _ p t => p t) (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  obtain ⟨S,V,hV,hVS,hLaw⟩ := ISDE.Finite.exists_closedParticleSolution_onBasis
    (riderValkoSourceBasis hB) hInd ν (positiveISDERowHomeomorph n x)
  obtain ⟨μ,_,hSDE,hμ⟩ := riderValko_weakLaw_of_native_trajectory F B hB ν x S V hV hVS
  have he : μ = riderValkoISDEFiniteLaw ν x := ProbabilityMeasure.toMeasure_injective (hμ.trans hLaw)
  rwa [he] at hSDE

end GLNSpde
