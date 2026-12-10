import ISDE.WeakSolution
import ISDE.Finite.MatrixRestartBasis

/-! The joint-path Brownian driver specification yields the actual finite
Brownian source used by the unscaled stochastic equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem indep_comap_postcomp {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {X : Ω → E} {g : E → G} {m : MeasurableSpace Ω}
    (h : Indep (MeasurableSpace.comap X inferInstance) m P) (hg : Measurable g) :
    Indep (MeasurableSpace.comap (g ∘ X) inferInstance) m P := by
  apply indep_of_indep_of_le_left h
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

private theorem hasIndepIncrements_of_adapted_increment_indep [IsProbabilityMeasure P]
    (F : Filtration Time (inferInstance : MeasurableSpace Ω)) (X : Time → Ω → ℝ)
    (hX : ∀ t, Measurable[F t] (X t))
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun w => X t w - X s w) inferInstance) (F s) P) :
    HasIndepIncrements X P := by
  classical
  apply hasIndepIncrements_iff_nat.mpr
  intro t ht
  let D (i : ℕ) (w : Ω) := X (t (i+1)) w - X (t i) w
  change iIndepFun D P
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S A hA
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hlt hRec =>
      have hNot : j ∉ S := fun h => (lt_irrefl j) (hlt j h)
      have hSub (i : ℕ) (hi : i ∈ S) : MeasurableSet[F (t j)] (D i ⁻¹' A i) := by
        have hMeas : Measurable[F (t (i+1))] (D i) :=
          (hX (t (i+1))).sub ((hX (t i)).mono (F.mono (ht (Nat.le_succ i))) le_rfl)
        exact (hMeas.mono (F.mono (ht (hlt i hi))) le_rfl) (hA i (Finset.mem_insert_of_mem hi))
      have hPast : MeasurableSet[F (t j)] (⋂ i ∈ S, D i ⁻¹' A i) := S.measurableSet_biInter hSub
      have hNow : MeasurableSet[MeasurableSpace.comap (D j) inferInstance] (D j ⁻¹' A j) :=
        ⟨A j,hA j (Finset.mem_insert_self j S),rfl⟩
      have hI := (hind (t j) (t (j+1)) (ht (Nat.le_succ j))).indepSet_of_measurableSet hNow hPast
      rw [Finset.set_biInter_insert, Finset.prod_insert hNot, hI.measure_inter_eq_mul,
        hRec (fun i hi => hA i (Finset.mem_insert_of_mem hi))]

variable [IsProbabilityMeasure P]

/-- The finite Brownian source of a checked `BrownianDrivers` witness,
with the original common filtration. -/
def brownianDriversSourceBasis (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (B : Fin N → Ω → Path ℝ) (h : BrownianDrivers P F B) : SourceBrownianBasis N Ω P where
  B i t w := B i w t
  filtration := F
  adapted i t := (h.1 i t).stronglyMeasurable
  independent i s t hst := indep_comap_postcomp (h.2.2.2.2 s t hst).2 (measurable_pi_apply i)
  cross i j hij s t _ := (h.2.2.2.1.indepFun hij).comp
    ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s))
    ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s))
  joint i j _ s t hst := indep_comap_postcomp (h.2.2.2.2 s t hst).2
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  brownian i := by
    let X (t : Time) (w : Ω) := B i w t
    have hX t : Measurable[F t] (X t) := h.1 i t
    have hXlaw (t : Time) : HasLaw (X t) (gaussianReal 0 t) P := by
      refine ⟨((hX t).mono (F.le t) le_rfl).aemeasurable,?_⟩
      have he : (fun w => X t w - X 0 w) =ᵐ[P] X t := by
        filter_upwards [h.2.2.1] with w hw
        change X t w - B i w 0 = X t w
        rw [hw i, sub_zero]
      rw [← Measure.map_congr he]
      simpa only [tsub_zero] using (h.2.2.2.2 0 t zero_le).1 i
    have hind (s t : Time) (hst : s ≤ t) :
        Indep (MeasurableSpace.comap (fun w => X t w - X s w) inferInstance) (F s) P :=
      indep_comap_postcomp (h.2.2.2.2 s t hst).2 (measurable_pi_apply i)
    exact ⟨(hasIndepIncrements_of_adapted_increment_indep F X hX hind).isPreBrownianReal_of_hasLaw hXlaw,
      Eventually.of_forall fun w => (B i w).continuous⟩

/-- Independence of the entire driver paths is preserved by this
representation of the Brownian basis. -/
theorem brownianDriversSourceBasis_independent_paths (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (B : Fin N → Ω → Path ℝ) (h : BrownianDrivers P F B) :
    iIndepFun (fun i w t => (brownianDriversSourceBasis F B h).B i t w) P :=
  h.2.2.2.1.comp (fun _ (p : Path ℝ) t => p t) (fun _ =>
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t)

end ISDE.Finite
