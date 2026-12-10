import ISDE.Finite.ParticleDriftPrimitive

/-! Realize the exact weak equation (10) on the joint canonical state
and Brownian path space. -/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal Topology

namespace ISDE.Finite

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1300000 in


theorem solvesFiniteSDE_of_jointPathMap (η : ℝ) (V : Ω → Path (WFin N)) (hV : Measurable V)
    (B : Fin N → Ω → Path ℝ) (hB : ∀ i, Measurable (B i))
    (hDriver : let G := fun w => (V w, fun i => B i w)
      BrownianDrivers (P.map G)
        (Filtration.natural jointParticleEvaluation (fun t => (measurable_jointParticleEvaluation t).stronglyMeasurable))
        (fun i (p : JointParticlePath N) => p.2 i))
    (hInt : ∀ᵐ w ∂P, ∀ i a b, IntervalIntegrable (finiteDriftRate η i (V w)) volume a b)
    (hSum : ∀ i t, TendstoInMeasure P
      (fun n w => itoSum (fun s => (V w s).val i) (B i w) t n) atTop
      (fun w => finiteParticleResidual η i t (V w))) :
    SolvesSDE (fun i (s : WFin N) => s.val i) (finiteDrift η)
      (ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω) V) := by
  let G : Ω → JointParticlePath N := fun w => (V w, fun i => B i w)
  have hG : Measurable G := hV.prodMk (Measurable.of_eval hB)
  let ν : ProbabilityMeasure (JointParticlePath N) := ProbabilityMeasure.map ⟨P,inferInstance⟩ G
  have hν : (ν : Measure (JointParticlePath N)).map Prod.fst = P.map V := by
    change (P.map G).map Prod.fst = P.map V
    rw [Measure.map_map measurable_fst hG]
    rfl
  have hae {q : Path (WFin N) → Prop} (hq : ∀ᵐ p ∂P.map V, q p) :
      ∀ᵐ p ∂(ν : Measure (JointParticlePath N)), q p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hν.symm ▸ hq)
  have hI (i : Fin N) : ∀ᵐ p ∂P.map V, ∀ a b, IntervalIntegrable (finiteDriftRate η i p) volume a b :=
    ae_finiteDriftRate_intervalIntegrable_map V hV η i (hInt.mono fun _ h => h i)
  choose R hR hRI using fun i => exists_finiteParticleResidualVersion η i (hI i)
  have hJoin (i : Fin N) : ∀ᵐ p ∂(ν : Measure (JointParticlePath N)), ∀ t,
      R i p.1 t = finiteParticleResidual η i t p.1 := hae (hRI i)
  refine ⟨ν,ProbabilityMeasure.toMeasure_injective hν,
    fun t => (measurable_jointParticleEvaluation t).stronglyMeasurable,hDriver,
    fun i p => R i p.1,fun i => (hR i).comp measurable_fst,?_,?_⟩
  · intro i t
    have hS := (tendstoInMeasure_map_iff_pullback hG (measurable_jointParticleItoSum i t)
      ((measurable_finiteParticleResidual η i t).comp measurable_fst)).mpr (hSum i t)
    exact hS.congr_right ((hJoin i).mono fun _ h => (h t).symm)
  · filter_upwards [ae_all_iff.mpr (fun i => hae (hI i)), ae_all_iff.mpr hJoin] with p hi hj i t
    refine ⟨hi i 0 (t:ℝ),?_⟩
    rw [hj i t]
    unfold finiteParticleResidual finiteDriftRate
    ring

end ISDE.Finite
