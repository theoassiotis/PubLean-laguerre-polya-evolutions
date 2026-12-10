import GLNSpde.Entire.HuaPickrellMarkedTests
import GLNSpde.Entire.HuaPickrellISDEState
import ISDE.Characteristic.CoupledStoppedMartingale
import ISDE.Probability.SkorokhodCoupling

/-! Weak closure of stopped marked tests on the common entire space. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace GLNSpde
open Draft

instance huaPickrellEntire_polishSpace : PolishSpace (LP (1/2)) :=
  (signedCanonicalHomeomorph.symm.trans signedISDEOmegaHomeomorph).isClosedEmbedding.polishSpace

private theorem huaPickrell_pathFiltration_eq :
    (Draft.pathFiltration : Filtration Time (inferInstance : MeasurableSpace (Path (LP (1/2))))) =
      ISDE.pathFiltration := by
  apply Filtration.ext
  funext t
  rw [ISDE.pathFiltration, Filtration.natural_eq_comap, MeasurableSpace.comap_process_pi]
  rfl

/-- The pinned coupling transfer accepts the same raw past tests on the
signed entire space. Only boundedness and convergence of the actual
stopped observables are required. -/
theorem hpRawPastTests_of_weakLim (ν : ℕ → PathLaw (LP (1/2))) (μ : PathLaw (LP (1/2)))
    (hν : Tendsto ν atTop (𝓝 μ))
    (Rn : ℕ → Time → Path (LP (1/2)) → ℝ) (R : Time → Path (LP (1/2)) → ℝ)
    (hMeas : ∀ t, Measurable (R t))
    (hConv : ∀ᵐ p ∂μ.toMeasure, ∀ pN, Tendsto pN atTop (𝓝 p) →
        ∀ t, Tendsto (fun n => Rn n t (pN n)) atTop (𝓝 (R t p)))
    (D : ℝ) (hBound : ∀ᶠ n in atTop, ∀ᵐ p ∂(ν n).toMeasure, ∀ t, ‖Rn n t p‖ ≤ D)
    (hTest : ∀ᶠ n in atTop, hpRawPastTests (ν n).toMeasure (Rn n)) :
    hpRawPastTests μ.toMeasure R := by
  letI := ISDE.polishSpace_path (LP (1/2))
  obtain ⟨c, hCouplingN, hCoupling, hPath⟩ := ISDE.Skorokhod.exists_coupling_of_weak_tendsto ν μ hν
  let Ω := (ℕ → Path (LP (1/2))) × Path (LP (1/2))
  let pn (n : ℕ) (w : Ω) := w.1 n
  let p (w : Ω) := w.2
  have hpn (n : ℕ) : AEMeasurable (pn n) c.toMeasure :=
    ((measurable_pi_apply n).comp measurable_fst).aemeasurable
  have hp : AEMeasurable p c.toMeasure := measurable_snd.aemeasurable
  have hLawN (n : ℕ) : c.toMeasure.map (pn n) = (ν n).toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hCouplingN n]
  have hLaw : c.toMeasure.map p = μ.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hCoupling]
  have hR : ∀ t, ∀ᵐ w ∂c.toMeasure,
      Tendsto (fun n => Rn n t (pn n w)) atTop (𝓝 (R t (p w))) := by
    intro t
    filter_upwards [hPath, ae_of_ae_map hp (hLaw.symm ▸ hConv)] with w hw hA
    exact hA (fun n => pn n w) hw t
  have hB : ∀ᶠ n in atTop, ∀ᵐ w ∂c.toMeasure, ∀ t, ‖Rn n t (pn n w)‖ ≤ D :=
    hBound.mono fun n hn => ae_of_ae_map (hpn n) ((hLawN n).symm ▸ hn)
  have hStep (s t : Time) (hst : s ≤ t) :=
    ISDE.coupled_stoppedObservables_setIntegral_eq c.toMeasure s pn p hpn hp hPath
      (fun n => (ν n).toMeasure) μ.toMeasure hLawN hLaw
      (fun n => Rn n t) (fun n => Rn n s) (R t) (R s)
      (hTest.mono fun n hn => (hn.1 t).aemeasurable) (hTest.mono fun n hn => (hn.1 s).aemeasurable)
      (hMeas t).aemeasurable (hMeas s).aemeasurable (hR t) (hR s) (fun _ => D) (integrable_const D)
      (hB.mono fun _ hb => hb.mono fun _ hw => ⟨hw t, hw s⟩)
      (hTest.mono fun _ hn A hA => hn.2 s t hst A (by
        rw [huaPickrell_pathFiltration_eq]
        exact hA))
  refine ⟨fun t => (hStep t t le_rfl).1.1, fun s t hst => ?_⟩
  intro A hA
  apply (hStep s t hst).2 A
  rw [huaPickrell_pathFiltration_eq] at hA
  exact hA

end GLNSpde
