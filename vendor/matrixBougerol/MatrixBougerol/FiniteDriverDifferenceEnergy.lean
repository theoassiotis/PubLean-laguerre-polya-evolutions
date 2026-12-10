module

public import MatrixBougerol.ContinuousBilinearIto
public import MatrixBougerol.ContinuousMatrixItoProduct
public import LaguerreEvolution.Internal.CoupledMeanSquareBounds

/-! The squared Euclidean energy of an actual continuous finite-driver SDE.
All noise terms are canonical local integrals; no state or moment cap occurs. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousFiniteDriverItoProduct
open MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousMatrixItoProduct

namespace MatrixBougerol.FiniteDriverDifferenceEnergy

variable {Ω : Type*} {n m : ℕ}

noncomputable def energy (Z : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, (Z i t ω) ^ 2

noncomputable def energyDrift (Z a : Fin n → ℝ≥0 → Ω → ℝ)
    (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, (Z i t ω * a i t ω + Z i t ω * a i t ω + ∑ j, H i j t ω * H i j t ω)

noncomputable def energyDiffusion (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ) (j : Fin m) : ℝ≥0 → Ω → ℝ :=
  finiteLinearProcess (fun _ => 2) (fun i t ω => Z i t ω * H i j t ω)

theorem energy_nonneg (Z : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ energy Z t ω := Finset.sum_nonneg fun _i _ => sq_nonneg _

theorem energy_eq_zero_iff (Z : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    energy Z t ω = 0 ↔ ∀ i, Z i t ω = 0 := by
  constructor
  · intro h i
    have hi : (Z i t ω)^2 ≤ energy Z t ω :=
      Finset.single_le_sum (fun k _ => sq_nonneg (Z k t ω)) (Finset.mem_univ i)
    rw [h] at hi
    exact (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  · intro h
    simp [energy, h]

theorem energy_zero {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z : Fin n → ℝ≥0 → Ω → ℝ) (hZ0 : ∀ᵐ ω ∂P, ∀ i, Z i 0 ω = 0) :
    energy Z 0 =ᵐ[P] 0 := by
  filter_upwards [hZ0] with ω hω
  simp [energy, hω]

theorem energy_adapted {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (hZa : ∀ i, StronglyAdapted ℱ (Z i)) : StronglyAdapted ℱ (energy Z) :=
  fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ => (hZa i t).pow 2

theorem energy_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (hZc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => Z i t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => energy Z t ω) := by
  filter_upwards [ae_all_iff.mpr hZc] with ω hω
  exact continuous_finsetSum _ fun i _ => (hω i).pow 2

theorem energyDrift_adapted {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z a : Fin n → ℝ≥0 → Ω → ℝ)
    (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hZa : ∀ i, StronglyAdapted ℱ (Z i)) (haa : ∀ i, StronglyAdapted ℱ (a i))
    (hHa : ∀ i j, StronglyAdapted ℱ (H i j)) : StronglyAdapted ℱ (energyDrift Z a H) :=
  fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (((hZa i t).mul (haa i t)).add ((hZa i t).mul (haa i t))).add
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hHa i j t).mul (hHa i j t))

theorem energyDrift_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z a : Fin n → ℝ≥0 → Ω → ℝ) (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hZc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => Z i t ω))
    (hac : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => a i t ω))
    (hHc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => H i j t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => energyDrift Z a H t ω) := by
  filter_upwards [ae_all_iff.mpr hZc, ae_all_iff.mpr hac,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hHc i)] with ω hz ha hh
  exact continuous_finsetSum _ fun i _ => ((hz i).mul (ha i) |>.add ((hz i).mul (ha i))).add
    (continuous_finsetSum _ fun j _ => (hh i j).mul (hh i j))

theorem energyDiffusion_adapted {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hZa : ∀ i, StronglyAdapted ℱ (Z i)) (hHa : ∀ i j, StronglyAdapted ℱ (H i j))
    (j : Fin m) : StronglyAdapted ℱ (energyDiffusion Z H j) :=
  finiteLinearProcess_adapted ℱ _ _ fun i t => (hZa i t).mul (hHa i j t)

theorem energyDiffusion_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Z : Fin n → ℝ≥0 → Ω → ℝ) (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hZc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => Z i t ω))
    (hHc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => H i j t ω)) (j : Fin m) :
    ∀ᵐ ω ∂P, Continuous (fun t => energyDiffusion Z H j t ω) :=
  finiteLinearProcess_continuous _ _ fun i => ((hZc i).and (hHc i j)).mono fun _ h => h.1.mul h.2

theorem energy_sde {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (Z a : Fin n → ℝ≥0 → Ω → ℝ) (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hZa : ∀ i, StronglyAdapted ℱ (Z i))
    (hZc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => Z i t ω))
    (hac : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => a i t ω))
    (hHa : ∀ i j, StronglyAdapted ℱ (H i j))
    (hHc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => H i j t ω))
    (hZI : ∀ i S, (fun ω => Z i S ω - Z i 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a i r.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H i j) (hHa i j) (hHc i j) S ω) :
    ∀ᵐ ω ∂P, ∀ T, energy Z T ω - energy Z 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), energyDrift Z a H r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (energyDiffusion Z H j)
        (energyDiffusion_adapted ℱ Z H hZa hHa j)
        (energyDiffusion_continuous Z H hZc hHc j) T ω := by
  have hp i := continuous_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    (Z i) (Z i) (a i) (a i) (hZa i) (hZa i) (hZc i) (hZc i)
    ((hac i).mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t)
    ((hac i).mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t)
    (H i) (H i) (hHa i) (hHa i) (hHc i) (hHc i) (hZI i) (hZI i)
  have hl j := continuousLocalIto_finite_linear (hB j) ℱ (hBa j) (hind j) (fun _ : Fin n => (2 : ℝ))
    (fun i t ω => Z i t ω * H i j t ω) (fun i t => (hZa i t).mul (hHa i j t))
    (fun i => ((hZc i).and (hHc i j)).mono fun _ h => h.1.mul h.2)
  filter_upwards [ae_all_iff.mpr hp, ae_all_iff.mpr hl, ae_all_iff.mpr hZc,
    ae_all_iff.mpr hac, ae_all_iff.mpr fun i => ae_all_iff.mpr (hHc i)] with ω hp hl hz ha hh
  intro T
  let d := fun i (r : ℝ) => Z i r.toNNReal ω * a i r.toNNReal ω +
    Z i r.toNNReal ω * a i r.toNNReal ω + ∑ j, H i j r.toNNReal ω * H i j r.toNNReal ω
  have hd i : IntegrableOn (d i) (Ioc (0 : ℝ) (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    apply Continuous.intervalIntegrable
    exact (((hz i).comp continuous_real_toNNReal).mul ((ha i).comp continuous_real_toNNReal) |>.add
      (((hz i).comp continuous_real_toNNReal).mul ((ha i).comp continuous_real_toNNReal))).add
        (continuous_finsetSum _ fun j _ => ((hh i j).comp continuous_real_toNNReal).mul
          ((hh i j).comp continuous_real_toNNReal))
  have hint : (∫ r in Ioc (0 : ℝ) (T : ℝ), energyDrift Z a H r.toNNReal ω) =
      ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), d i r :=
    integral_finsetSum _ fun i _ => hd i
  have hn : (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (energyDiffusion Z H j)
      (energyDiffusion_adapted ℱ Z H hZa hHa j)
      (energyDiffusion_continuous Z H hZc hHc j) T ω) =
      ∑ i, ((∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) (Z i) (H i j)
        (hZa i) (hHa i j) (hZc i) (hHc i j) T ω) +
        ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) (Z i) (H i j)
          (hZa i) (hHa i j) (hZc i) (hHc i j) T ω) := by
    calc
      _ = ∑ j, ∑ i, 2 * weightedLocalIto (hB j) ℱ (hBa j) (hind j) (Z i) (H i j)
          (hZa i) (hHa i j) (hZc i) (hHc i j) T ω := Finset.sum_congr rfl fun j _ => hl j T
      _ = _ := by rw [Finset.sum_comm]; simp only [two_mul, Finset.sum_add_distrib]
  have hs := congrArg (fun f : Fin n → ℝ => ∑ i, f i)
    (funext fun i => hp i T)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  rw [hint, hn]
  dsimp only [energy, d]
  simp only [pow_two, Finset.sum_add_distrib]
  linarith only [hs]

/-- Coordinatewise global Lipschitz control in the actual finite Pi norm
implies a Euclidean-square difference bound, without a norm identification. -/
theorem lipschitz_difference_sq_le_energy (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (x y : Fin n → ℝ) :
    (f x - f y) ^ 2 ≤ (L : ℝ) ^ 2 * ∑ i, (x i - y i) ^ 2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg (f x - f y)) (hf.norm_sub_le x y) 2
  have hn := mul_le_mul_of_nonneg_left (finite_pi_norm_sq_le_sum_sq n (x-y)) (sq_nonneg (L : ℝ))
  simp only [mul_pow, Real.norm_eq_abs, sq_abs] at hh
  simpa only [Pi.sub_apply] using hh.trans hn

theorem sum_twice_mul_bound (z v : Fin n → ℝ) (C : ℝ)
    (hv : ∀ i, (v i)^2 ≤ C * ∑ k, (z k)^2) :
    |∑ i, 2 * (z i * v i)| ≤ (n : ℝ) * (1+C) * ∑ i, (z i)^2 := by
  have hi i : |2 * (z i * v i)| ≤ (1+C) * ∑ k, (z k)^2 := by
    have hz : (z i)^2 ≤ ∑ k, (z k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ i)
    apply abs_le.mpr
    constructor
    · nlinarith only [hz, hv i, sq_nonneg (z i + v i)]
    · nlinarith only [hz, hv i, sq_nonneg (z i - v i)]
  calc
    _ ≤ ∑ i, |2 * (z i * v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (1+C) * ∑ k, (z k)^2 := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp; ring

/-- Relative energy drift bound from genuine pointwise coefficient-difference
square bounds. This is deterministic coefficient arithmetic, not uniqueness. -/
theorem energyDrift_bound (Z a : Fin n → ℝ≥0 → Ω → ℝ)
    (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ) (Cb Cσ : ℝ) (t : ℝ≥0) (ω : Ω)
    (ha : ∀ i, (a i t ω)^2 ≤ Cb * energy Z t ω)
    (hH : ∀ i j, (H i j t ω)^2 ≤ Cσ * energy Z t ω) :
    |energyDrift Z a H t ω| ≤
      ((n : ℝ) * (1+Cb) + (n : ℝ) * (m : ℝ) * Cσ) * energy Z t ω := by
  have hb := sum_twice_mul_bound (fun i => Z i t ω) (fun i => a i t ω) Cb ha
  have hq0 : 0 ≤ ∑ i, ∑ j, (H i j t ω)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hq : (∑ i, ∑ j, (H i j t ω)^2) ≤ (n : ℝ)*(m : ℝ)*Cσ*energy Z t ω := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin m, Cσ*energy Z t ω :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hH i j
      _ = _ := by simp; ring
  have he : energyDrift Z a H t ω = (∑ i, 2*(Z i t ω * a i t ω)) +
      ∑ i, ∑ j, (H i j t ω)^2 := by
    simp only [energyDrift, Finset.sum_add_distrib, pow_two, two_mul]
  rw [he]
  have hx := abs_add_le (∑ i, 2*(Z i t ω * a i t ω)) (∑ i, ∑ j, (H i j t ω)^2)
  rw [abs_of_nonneg hq0] at hx
  dsimp only [energy] at *
  nlinarith only [hx, hb, hq]

theorem energyDiffusion_bound (Z : Fin n → ℝ≥0 → Ω → ℝ)
    (H : Fin n → Fin m → ℝ≥0 → Ω → ℝ) (Cσ : ℝ) (j : Fin m) (t : ℝ≥0) (ω : Ω)
    (hH : ∀ i, (H i j t ω)^2 ≤ Cσ * energy Z t ω) :
    |energyDiffusion Z H j t ω| ≤ (n : ℝ)*(1+Cσ)*energy Z t ω := by
  exact sum_twice_mul_bound (fun i => Z i t ω) (fun i => H i j t ω) Cσ hH

theorem lipschitz_drift_energy_bound
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσ : ∀ i j, LipschitzWith Lσ (fun z => σ z i j))
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ≥0) (ω : Ω) :
    |energyDrift (fun i t ω => X t ω i - Y t ω i)
      (fun i t ω => b (X t ω) i - b (Y t ω) i)
      (fun i j t ω => σ (X t ω) i j - σ (Y t ω) i j) t ω| ≤
      ((n : ℝ)*(1+(Lb : ℝ)^2) + (n : ℝ)*(m : ℝ)*(Lσ : ℝ)^2) *
        energy (fun i t ω => X t ω i - Y t ω i) t ω := by
  exact energyDrift_bound _ _ _ ((Lb : ℝ)^2) ((Lσ : ℝ)^2) t ω
    (fun i => lipschitz_difference_sq_le_energy _ Lb (hb i) _ _)
    (fun i j => lipschitz_difference_sq_le_energy _ Lσ (hσ i j) _ _)

theorem lipschitz_diffusion_energy_bound
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (Lσ : ℝ≥0)
    (hσ : ∀ i j, LipschitzWith Lσ (fun z => σ z i j))
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (j : Fin m) (t : ℝ≥0) (ω : Ω) :
    |energyDiffusion (fun i t ω => X t ω i - Y t ω i)
      (fun i j t ω => σ (X t ω) i j - σ (Y t ω) i j) j t ω| ≤
      (n : ℝ)*(1+(Lσ : ℝ)^2)*energy (fun i t ω => X t ω i - Y t ω i) t ω := by
  exact energyDiffusion_bound _ _ ((Lσ : ℝ)^2) j t ω
    (fun i => lipschitz_difference_sq_le_energy _ Lσ (hσ i j) _ _)

theorem continuousLocalIto_sub {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hB ℱ hBa hind (fun t ω => K t ω - L t ω)
        (fun t => (hKa t).sub (hLa t))
        ((hKc.and hLc).mono fun _ h => h.1.sub h.2) T ω =
      continuousLocalIto hB ℱ hBa hind K hKa hKc T ω -
        continuousLocalIto hB ℱ hBa hind L hLa hLc T ω := by
  let F : Bool → ℝ≥0 → Ω → ℝ := fun q => if q then K else L
  let c : Bool → ℝ := fun q => if q then 1 else -1
  have hFa q : StronglyAdapted ℱ (F q) := by cases q <;> assumption
  have hFc q : ∀ᵐ ω ∂P, Continuous (fun t => F q t ω) := by cases q <;> assumption
  have heq : finiteLinearProcess c F = fun t ω => K t ω - L t ω := by
    funext t ω
    simp [finiteLinearProcess, F, c, sub_eq_add_neg]
  have hi := continuousLocalIto_finite_linear hB ℱ hBa hind c F hFa hFc
  have he := continuousLocalIto_eq_of_integrand_eq hB ℱ hBa hind (finiteLinearProcess c F)
    (fun t ω => K t ω - L t ω)
    (finiteLinearProcess_adapted ℱ c F hFa) (fun t => (hKa t).sub (hLa t))
    (finiteLinearProcess_continuous c F hFc) ((hKc.and hLc).mono fun _ h => h.1.sub h.2) heq
  filter_upwards [hi] with ω hω
  intro T
  rw [he] at hω
  have h := hω T
  simp only [F, c, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    neg_one_mul, one_mul] at h
  linarith only [h]

/-- Two absolute canonical SDEs with the same arbitrary initial random state
produce the genuine zero-initial difference SDE. No initial/state moment is used. -/
theorem difference_residual {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσ : ∀ i j, LipschitzWith Lσ (fun z => σ z i j))
    (ξ : Ω → Fin n → ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (fun t ω => σ (X t ω) i j)
        (fun t => (hσ i j).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσ i j).continuous.comp hc) T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[P] fun ω => ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) +
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (fun t ω => σ (Y t ω) i j)
        (fun t => (hσ i j).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (hσ i j).continuous.comp hc) T ω) :
    (∀ᵐ ω ∂P, ∀ i, X 0 ω i - Y 0 ω i = 0) ∧
    (∀ i T, (fun ω => (X T ω i-Y T ω i) - (X 0 ω i-Y 0 ω i) -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i - b (Y r.toNNReal ω) i) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => σ (X t ω) i j - σ (Y t ω) i j)
        (fun t => ((hσ i j).continuous.comp_stronglyMeasurable (hXa t)).sub
          ((hσ i j).continuous.comp_stronglyMeasurable (hYa t)))
        ((hXc.and hYc).mono fun _ h => ((hσ i j).continuous.comp h.1).sub
          ((hσ i j).continuous.comp h.2)) T ω) := by
  let K := fun i j t ω => σ (X t ω) i j
  let L := fun i j t ω => σ (Y t ω) i j
  have hKa i j : StronglyAdapted ℱ (K i j) := fun t =>
    (hσ i j).continuous.comp_stronglyMeasurable (hXa t)
  have hLa i j : StronglyAdapted ℱ (L i j) := fun t =>
    (hσ i j).continuous.comp_stronglyMeasurable (hYa t)
  have hKc i j : ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω) :=
    hXc.mono fun _ hc => (hσ i j).continuous.comp hc
  have hLc i j : ∀ᵐ ω ∂P, Continuous (fun t => L i j t ω) :=
    hYc.mono fun _ hc => (hσ i j).continuous.comp hc
  have h0 (i : Fin n) : ∀ᵐ ω ∂P, X 0 ω i - Y 0 ω i = 0 := by
    filter_upwards [hXeq i 0, hYeq i 0,
      ae_all_iff.mpr fun j => continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j)
        (K i j) (hKa i j) (hKc i j),
      ae_all_iff.mpr fun j => continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j)
        (L i j) (hLa i j) (hLc i j)] with ω hx hy hk hl
    change X 0 ω i = ξ ω i + _ + ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
      (K i j) (hKa i j) (hKc i j) 0 ω at hx
    change Y 0 ω i = ξ ω i + _ + ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
      (L i j) (hLa i j) (hLc i j) 0 ω at hy
    simp only [hk, hl, Pi.zero_apply, Finset.sum_const_zero, Ioc_self, setIntegral_empty,
      add_zero, NNReal.coe_zero] at hx hy
    rw [hx, hy, sub_self]
  refine ⟨ae_all_iff.mpr h0, ?_⟩
  intro i T
  have he j := continuousLocalIto_sub (hB j) ℱ (hBa j) (hind j)
    (K i j) (L i j) (hKa i j) (hLa i j) (hKc i j) (hLc i j)
  filter_upwards [hXeq i T, hYeq i T, h0 i, hXc, hYc, ae_all_iff.mpr he]
    with ω hx hy hz hxc hyc he
  have hxint : IntegrableOn (fun r : ℝ => b (X r.toNNReal ω) i) (Ioc (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hb i).continuous.comp hxc).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
  have hyint : IntegrableOn (fun r : ℝ => b (Y r.toNNReal ω) i) (Ioc (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hb i).continuous.comp hyc).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
  have hs := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => he j T
  rw [Finset.sum_sub_distrib] at hs
  rw [integral_sub hxint hyint, hz]
  change _ = ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (fun t ω => K i j t ω - L i j t ω) _ _ T ω
  rw [hs]
  change X T ω i = ξ ω i + _ + ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (K i j) (hKa i j) (hKc i j) T ω at hx
  change Y T ω i = ξ ω i + _ + ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (L i j) (hLa i j) (hLc i j) T ω at hy
  linarith only [hx, hy]

end MatrixBougerol.FiniteDriverDifferenceEnergy
