module

public import OrbitalBeta.Foundations.ConditionalKernelIdempotence

/-! Measurable maps into countably separated spaces are constant along their
regular conditional fibers, without countability assumptions on the conditioning algebra. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
namespace OrbitalBeta.Foundations

theorem ae_condExpKernel_ae_eq_map {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [mF : MeasurableSpace F] [StandardBorelSpace Ω] [Nonempty Ω] [CountablySeparated F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {f : Ω → F} (hf : @Measurable Ω F m mF f) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂condExpKernel (mΩ := mΩ) μ m a, f b = f a := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨g,hg,hginj⟩ := measurable_injection_nat_bool_of_countablySeparated F
  let h : ℕ → Ω → ℝ := fun n x => if g (f x) n then 1 else 0
  have hh (n : ℕ) : @Measurable Ω ℝ m inferInstance (h n) := by
    exact (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply n).comp (hg.comp hf))
  have hn (n : ℕ) : ∀ᵐ a ∂μ, ∀ᵐ b ∂condExpKernel μ m a, h n b = h n a := by
    apply ae_condExpKernel_ae_eq_of_measurable μ m hm (hh n) 1
    intro x
    dsimp [h]
    split <;> norm_num
  have hall : ∀ᵐ a ∂μ, ∀ n, ∀ᵐ b ∂condExpKernel μ m a, h n b = h n a := ae_all_iff.mpr hn
  filter_upwards [hall] with a ha
  filter_upwards [ae_all_iff.mpr ha] with b hb
  apply hginj
  funext n
  have hbit : Function.Injective (fun b : Bool => if b then (1 : ℝ) else 0) := by
    intro x y hxy
    cases x <;> cases y <;> simp_all
  exact hbit (hb n)

theorem ae_condExpKernel_map_eq_dirac {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [mF : MeasurableSpace F] [StandardBorelSpace Ω] [Nonempty Ω] [CountablySeparated F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {f : Ω → F} (hf : @Measurable Ω F m mF f) :
    ∀ᵐ a ∂μ, @Measure.map Ω F mΩ mF f (condExpKernel (mΩ := mΩ) μ m a) =
      Measure.dirac (f a) := by
  let : MeasurableSpace Ω := mΩ
  filter_upwards [ae_condExpKernel_ae_eq_map μ m hm hf] with a ha
  rw [Measure.map_congr ha]
  simp

end OrbitalBeta.Foundations
