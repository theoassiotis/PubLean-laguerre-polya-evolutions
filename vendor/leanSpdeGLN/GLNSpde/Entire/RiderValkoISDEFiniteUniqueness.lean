import GLNSpde.Entire.RiderValkoISDEFinite
import GLNSpde.Finite.RiderValkoFinitePathwise

/-! Arbitrary finite Rider–Valkó weak laws agree with the actual native
law on the closed nonnegative chamber. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency true

namespace GLNSpde
open Draft

private theorem rvPhysical_dyadic_measurable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (V : Ω → Path (WPlus n)) (hV : Measurable V)
    (B : Fin n → Ω → Path ℝ) (hB : ∀ i, Measurable (B i))
    (i : Fin n) (T : Time) (k : ℕ) :
    Measurable (itoSum (fun t ω => (V ω t).val i) (fun t ω => B i ω t) T k) := by
  unfold itoSum
  apply Finset.measurable_sum
  intro j _
  have hv (t : Time) : Measurable (fun ω => (V ω t).val i) :=
    ((measurable_pi_apply i).comp measurable_subtype_coe).comp
      ((ContinuousMap.measurable_eval t).comp hV)
  have hb (t : Time) : Measurable (fun ω => B i ω t) :=
    (ContinuousMap.measurable_eval t).comp (hB i)
  exact (hv _).mul ((hb _).sub (hb _))

/-- The native point-start kernel has the receiving deterministic start. -/
theorem riderValkoISDEFiniteLaw_startsAt (ν : ℝ) {n : ℕ} (x : WPlus n) :
    startsAt (riderValkoISDEFiniteLaw ν x) x := by
  let y : ISDE.WFin n := positiveISDERowHomeomorph n x
  let M := ISDE.Finite.finiteMatrixSpectralPathKernel ν n y
  let ev (p : Path (ISDE.WFin n)) := p 0
  change ∀ᵐ p ∂M, p 0 = y
  have hm : ∀ᵐ z ∂M.map ev, z ∈ ({y} : Set (ISDE.WFin n)) := by
    have hMap : M.map ev = Measure.dirac y := ISDE.Finite.finiteMatrixSpectralPathKernel_starts ν y
    rw [hMap]
    simp
  exact (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable (measurableSet_singleton y)).mp hm

set_option maxHeartbeats 850000 in
/-- Every receiving weak law of equation (13) equals the checked native law
at the same deterministic start, including repeated and zero coordinates. -/
theorem riderValkoISDEFiniteLaw_unique (ν : ℝ) {n : ℕ} (x : WPlus n)
    (μ : PathLaw (WPlus n)) (h₀ : startsAt μ x)
    (hSDE : solvesSDE μ (fun y i => y.val i) (fun y i => y.val i)
      (fun y i => rvFiniteDrift ν y.val i)) :
    μ = riderValkoISDEFiniteLaw ν x := by
  obtain ⟨Ω,m,P,F,X,B,hX,hXlaw,hXa,_,hB,hXi,hXdyad⟩ := hSDE
  let : MeasurableSpace Ω := m
  let M : Measure Ω := P
  have : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (P : Measure Ω))
  have hXa' (t : Time) : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := WPlus n)]
    exact hXa t
  have hX₀ : ∀ᵐ ω ∂M, X ω 0 = x := by
    rw [startsAt, ← hXlaw] at h₀
    exact ae_of_ae_map hX.aemeasurable h₀
  have hInd : iIndepFun (fun i ω t => B i ω t) M := hB.2.1.comp
    (fun _ p t => p t) (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  obtain ⟨S,Y,hY,hYS,hYlaw⟩ := ISDE.Finite.exists_closedParticleSolution_onBasis
    (riderValkoSourceBasis hB) hInd ν (positiveISDERowHomeomorph n x)
  obtain ⟨hInt,hDyad⟩ := riderValko_native_trajectory_dyadic F B hB ν x S
  have hYi : ∀ᵐ ω ∂M, ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (Y ω r.toNNReal).val i) volume 0 T := by
    filter_upwards [hInt,hYS] with ω hInt hYS i T
    simpa only [hYS] using hInt i 0 T
  have hYdyad (i : Fin n) (T : Time) : TendstoInMeasure M
      (fun k => itoSum (fun t ω => (Y ω t).val i) (fun t ω => B i ω t) T k) atTop
      (fun ω => (Y ω T).val i - (Y ω 0).val i -
        timeIntegral (fun t => rvFiniteDrift ν (Y ω t).val i) T) := by
    refine (hDyad i T).congr (fun k => ?_) ?_
    · filter_upwards [hYS] with ω h
      simp only [itoSum,h]
    · filter_upwards [hYS] with ω h
      simp only [h]
  have hY₀ : ∀ᵐ ω ∂M, Y ω 0 = x := by
    filter_upwards [hYS,S.initial] with ω hY hS
    exact Subtype.ext ((hY 0).trans hS)
  obtain ⟨G,hG,hFull,hTrace⟩ := exists_measurable_full_set hYS
  let Q : Measure G := M.comap Subtype.val
  have : IsProbabilityMeasure Q := fullMeasureTrace_probability G hG hFull
  have hMP : MeasurePreserving (Subtype.val : G → Ω) Q M := fullMeasureTrace_inclusion M G hG hFull
  let Ft := traceFiltration F G
  let C : Fin n → G → Path ℝ := fun i ω => B i ω.val
  let Xt : G → Path (WPlus n) := fun ω => X ω.val
  let Yt : G → Path (WPlus n) := fun ω => Y ω.val
  have hC : isBrownianFamily Q Ft C := isBrownianFamily_trace hB G hG hFull
  have hXta (t : Time) : Measurable[Ft t] (fun ω => Xt ω t) :=
    (hXa' t).comp (comap_measurable (Subtype.val : G → Ω))
  have hYta (t : Time) : Measurable[Ft t] (fun ω => Yt ω t) := by
    have he : (fun ω : G => (Yt ω t).val) = (fun ω : G => S.X t ω.val) :=
      funext fun ω => hTrace ω ω.property t
    have hmeas : Measurable[Ft t] (fun ω : G => (Yt ω t).val) := by
      rw [he]
      exact (S.adapted t).measurable.comp (comap_measurable (Subtype.val : G → Ω))
    exact hmeas.subtype_mk
  have hPull (V : Ω → Path (WPlus n)) (hV : Measurable V) (i : Fin n) (T : Time)
      (h : TendstoInMeasure M
        (fun k => itoSum (fun t ω => (V ω t).val i) (fun t ω => B i ω t) T k) atTop
        (fun ω => (V ω T).val i - (V ω 0).val i -
          timeIntegral (fun t => rvFiniteDrift ν (V ω t).val i) T)) :
      TendstoInMeasure Q
        (fun k => itoSum (fun t (ω : G) => (V ω.val t).val i) (fun t ω => C i ω t) T k) atTop
        (fun ω => (V ω.val T).val i - (V ω.val 0).val i -
          timeIntegral (fun t => rvFiniteDrift ν (V ω.val t).val i) T) := by
    exact matrix_tendstoInMeasure_pullback (Subtype.val : G → Ω) hMP
      (fun k => itoSum (fun t ω => (V ω t).val i) (fun t ω => B i ω t) T k)
      (fun ω => (V ω T).val i - (V ω 0).val i -
        timeIntegral (fun t => rvFiniteDrift ν (V ω t).val i) T)
      (fun k => (rvPhysical_dyadic_measurable V hV B hB.1 i T k).aestronglyMeasurable) h
  have hXtYt₀ : ∀ᵐ ω ∂Q, Xt ω 0 = Yt ω 0 := by
    filter_upwards [hMP.quasiMeasurePreserving.ae hX₀,
      hMP.quasiMeasurePreserving.ae hY₀] with ω hx hy
    exact hx.trans hy.symm
  have hEq := riderValko_sameBrownian_ae_eq ν hC Xt Yt hXta hYta
    ((hMP.quasiMeasurePreserving.ae hXi).mono fun _ h i T => h i (T : ℝ))
    (hMP.quasiMeasurePreserving.ae hYi)
    (fun i T => hPull X hX i T (hXdyad i T)) (fun i T => hPull Y hY i T (hYdyad i T)) hXtYt₀
  have hSameLaw : M.map X = M.map Y := by
    rw [← hMP.map_eq, Measure.map_map hX measurable_subtype_coe, Measure.map_map hY measurable_subtype_coe]
    exact Measure.map_congr hEq
  exact ProbabilityMeasure.toMeasure_injective (hXlaw.symm.trans (hSameLaw.trans hYlaw))

/-- Exact weak-law existence and uniqueness of the raw finite RV laws. -/
theorem riderValkoISDEFiniteLaw_specifiesFiniteLaws (ν : ℝ) :
    specifiesFiniteLaws (fun x => x.val) (fun x => rvFiniteDrift ν x.val) (fun x => x.val)
      (fun _ => riderValkoISDEFiniteLaw ν) := by
  intro n x μ
  constructor
  · rintro ⟨hStart,hSDE⟩
    exact riderValkoISDEFiniteLaw_unique ν x μ hStart hSDE
  · rintro rfl
    exact ⟨riderValkoISDEFiniteLaw_startsAt ν x, riderValkoISDEFiniteLaw_solvesSDE ν x⟩

end GLNSpde
