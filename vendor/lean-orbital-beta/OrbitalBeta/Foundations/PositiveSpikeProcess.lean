module

public import OrbitalBeta.Foundations.PositiveSpikeBoundary
public import OrbitalBeta.Foundations.PositiveSpikeOV
public import OrbitalBeta.Foundations.PositiveSpikeGamma
public import OrbitalBeta.Foundations.DirichletWeights
public import OrbitalBeta.Foundations.GammaMoments
public import OrbitalBeta.Foundations.OVStatistics
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-! An actual array law from independent rate-one Gamma increments.
The assertions here concern this explicit one-spike family only. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology
namespace OrbitalBeta.Foundations
open Draft

def positiveSpikeInput (t : PositiveTheta) : Measure (ℕ → ℝ) :=
  letI : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  Measure.infinitePi (fun _ : ℕ => gammaMeasure t.val 1)

instance positiveSpikeInput_isProbabilityMeasure (t : PositiveTheta) :
    IsProbabilityMeasure (positiveSpikeInput t) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  unfold positiveSpikeInput
  infer_instance

def positiveSpikeArray (scale : ℝ≥0) (c : ℝ) (g : ℕ → ℝ) : Array :=
  fun n => positiveSpikeRow n c
    (Real.toNNReal ((scale : ℝ) * ∑ i : Fin (n+1), g i))

theorem measurable_positiveSpikeArray (scale : ℝ≥0) (c : ℝ) :
    Measurable (positiveSpikeArray scale c) := by
  apply Measurable.of_eval
  intro n
  apply (continuous_positiveSpikeRow n c).measurable.comp
  exact measurable_real_toNNReal.comp
    (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i.val))

theorem measurable_positiveSpikeArray_joint :
    Measurable (fun p : (ℝ≥0 × ℝ) × (ℕ → ℝ) =>
      positiveSpikeArray p.1.1 p.1.2 p.2) := by
  apply Measurable.of_eval
  intro n
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  change Measurable (fun p : (ℝ≥0 × ℝ) × (ℕ → ℝ) =>
    if i = 0 then p.1.2 + (Real.toNNReal
      ((p.1.1 : ℝ) * ∑ j : Fin (n+1), p.2 j) : ℝ) else p.1.2)
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact measurable_fst.snd.add
      (((measurable_fst.fst.coe_nnreal_real).mul
        (Finset.measurable_fun_sum _ fun j _ =>
          (measurable_pi_apply j.val).comp measurable_snd)).real_toNNReal.coe_nnreal_real)
  · simpa only [hi, ite_false] using
      (measurable_fst.snd : Measurable (fun p : (ℝ≥0 × ℝ) × (ℕ → ℝ) => p.1.2))

def positiveSpikeProcess (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) : Law :=
  ⟨(positiveSpikeInput t).map (positiveSpikeArray scale c),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_positiveSpikeArray scale c).aemeasurable).mpr inferInstance⟩

theorem measurable_positiveSpikeProcess (t : PositiveTheta) :
    Measurable (fun p : ℝ≥0 × ℝ => positiveSpikeProcess t p.1 p.2) := by
  apply Measurable.subtype_mk
  have h := (Measure.measurable_map _ measurable_positiveSpikeArray_joint).comp
    (Measurable.map_prodMk_left (ν := positiveSpikeInput t))
  convert h using 1
  funext p
  exact (Measure.map_map measurable_positiveSpikeArray_joint measurable_prodMk_left).symm

theorem positiveSpikeInput_map_eval (t : PositiveTheta) (n : ℕ) :
    (positiveSpikeInput t).map (fun g => g n) = gammaMeasure t.val 1 := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact Measure.infinitePi_map_eval (fun _ : ℕ => gammaMeasure t.val 1) n

theorem positiveSpikeInput_ae_pos (t : PositiveTheta) :
    ∀ᵐ g ∂positiveSpikeInput t, ∀ n, 0 < g n := by
  rw [ae_all_iff]
  intro n
  exact (ae_map_iff (measurable_pi_apply n).aemeasurable
    (measurableSet_lt measurable_const measurable_id)).mp
      (by rw [positiveSpikeInput_map_eval]; exact gammaMeasure_ae_pos _ _)

theorem diagonal_positiveSpikeArray (scale : ℝ≥0) (c : ℝ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (n : ℕ) :
    diagonal (positiveSpikeArray scale c g) n = c + (scale : ℝ) * g n := by
  have hsum (n : ℕ) : 0 ≤ (scale : ℝ) * ∑ i : Fin (n+1), g i :=
    mul_nonneg scale.property (Finset.sum_nonneg fun i _ => hg i)
  cases n with
  | zero =>
    simp [diagonal, positiveSpikeArray, rowSum_positiveSpikeRow]
    exact mul_nonneg scale.property (hg 0)
  | succ n =>
    simp only [diagonal, positiveSpikeArray, rowSum_positiveSpikeRow,
      Real.coe_toNNReal _ (hsum _)]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    push_cast
    ring

theorem positiveSpikeProcess_map_diagonal (t : PositiveTheta) (scale : ℝ≥0)
    (c : ℝ) (n : ℕ) :
    (positiveSpikeProcess t scale c : Measure Array).map (fun a => diagonal a n) =
      (gammaMeasure t.val 1).map (fun x : ℝ => c + (scale : ℝ) * x) := by
  change ((positiveSpikeInput t).map _).map _ = _
  rw [Measure.map_map (measurable_diagonal n) (measurable_positiveSpikeArray scale c)]
  calc
    (positiveSpikeInput t).map ((fun a => diagonal a n) ∘ positiveSpikeArray scale c) =
        (positiveSpikeInput t).map (fun g => c + (scale : ℝ) * g n) := by
      apply Measure.map_congr
      filter_upwards [positiveSpikeInput_ae_pos t] with g hg
      exact diagonal_positiveSpikeArray scale c g (fun k => (hg k).le) n
    _ = ((positiveSpikeInput t).map (fun g => g n)).map
        (fun x : ℝ => c + (scale : ℝ) * x) := by
      exact (Measure.map_map (g := fun x : ℝ => c + (scale : ℝ) * x)
        (f := fun g : ℕ → ℝ => g n) (by fun_prop) (measurable_pi_apply n)).symm
    _ = _ := by rw [positiveSpikeInput_map_eval]

theorem positiveSpikeProcess_iIndepFun (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    iIndepFun (fun n a => diagonal a n) (positiveSpikeProcess t scale c : Measure Array) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_diagonal]
  simp only [positiveSpikeProcess_map_diagonal]
  change ((positiveSpikeInput t).map _).map _ = _
  rw [Measure.map_map (Measurable.of_eval measurable_diagonal)
    (measurable_positiveSpikeArray scale c)]
  calc
    (positiveSpikeInput t).map ((fun a n => diagonal a n) ∘ positiveSpikeArray scale c) =
        (positiveSpikeInput t).map (fun g n => c + (scale : ℝ) * g n) := by
      apply Measure.map_congr
      filter_upwards [positiveSpikeInput_ae_pos t] with g hg
      funext n
      exact diagonal_positiveSpikeArray scale c g (fun k => (hg k).le) n
    _ = _ := Measure.infinitePi_map_pi (fun _ : ℕ => gammaMeasure t.val 1)
      (f := fun _ (x : ℝ) => c + (scale : ℝ) * x) (fun _ => by fun_prop)

theorem positiveSpikeProcess_identical_marginals (t : PositiveTheta) (scale : ℝ≥0)
    (c : ℝ) (n : ℕ) :
    (positiveSpikeProcess t scale c : Measure Array).map (fun a => diagonal a n) =
      (positiveSpikeProcess t scale c : Measure Array).map (fun a => diagonal a 0) := by
  rw [positiveSpikeProcess_map_diagonal, positiveSpikeProcess_map_diagonal]

theorem positiveSpikeProcess_map_diagonal_eq_finiteDiagonalLaw (t : PositiveTheta)
    (scale : ℝ≥0) (c : ℝ) (n : ℕ) :
    (positiveSpikeProcess t scale c : Measure Array).map (fun a => diagonal a n) =
      finiteDiagonalLaw t (positiveSpikeOmega (scale * ⟨t.val, t.property.le⟩) c) := by
  rw [positiveSpikeProcess_map_diagonal, finiteDiagonalLaw_positiveSpikeOmega,
    ← gammaMeasure_map_div_rate_one t.property t.property,
    Measure.map_map (g := fun y : ℝ => c + ((scale * ⟨t.val, t.property.le⟩ : ℝ≥0) : ℝ) * y)
      (f := fun x : ℝ => x / t.val) (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  change c + (scale : ℝ) * x = c + ((scale : ℝ) * t.val) * (x / t.val)
  field_simp [t.property.ne']

theorem positiveSpikeProcess_iidDiagonal (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    IIDDiagonal (.finite t) (positiveSpikeOmega (scale * ⟨t.val, t.property.le⟩) c)
      (positiveSpikeProcess t scale c) := by
  refine ⟨positiveSpikeProcess_iIndepFun t scale c,
    positiveSpikeProcess_identical_marginals t scale c, ?_⟩
  intro n x
  rw [← charFun_finiteDiagonalLaw t _ x,
    ← positiveSpikeProcess_map_diagonal_eq_finiteDiagonalLaw t scale c n,
    charFun_apply_real, integral_map (measurable_diagonal n).aemeasurable (by fun_prop)]
  congr 1
  funext a
  congr 1
  ring

theorem positiveSpikeInput_iIndepFun (t : PositiveTheta) :
    iIndepFun (fun n (g : ℕ → ℝ) => g n) (positiveSpikeInput t) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

theorem positiveSpikeInput_map_fin (t : PositiveTheta) (N : ℕ) :
    (positiveSpikeInput t).map (fun g (i : Fin N) => g i) =
      Measure.pi (fun _ : Fin N => gammaMeasure t.val 1) := by
  have hind := iIndepFun.precomp (g := fun i : Fin N => i.val) Fin.val_injective
    (positiveSpikeInput_iIndepFun t)
  have h := hind.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
  simpa only [positiveSpikeInput_map_eval] using h

theorem positiveSpikeInput_map_fin_next (t : PositiveTheta) (N : ℕ) :
    (positiveSpikeInput t).map (fun g => ((fun i : Fin N => g i), g N)) =
      (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)).prod (gammaMeasure t.val 1) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have hsplit := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (N+1) => gammaMeasure t.val 1) (Fin.last N)).map_eq
  have h := congrArg (fun ρ : Measure (ℝ × (Fin N → ℝ)) => ρ.map Prod.swap) hsplit
  rw [Measure.map_map measurable_swap (by fun_prop), Measure.prod_swap] at h
  rw [← positiveSpikeInput_map_fin t (N+1),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove, Fin.init_def] using h

theorem positiveSpikeInput_map_sum (t : PositiveTheta) (n : ℕ) :
    (positiveSpikeInput t).map (fun g => ∑ i : Fin (n+1), g i) =
      gammaMeasure (((n+1 : ℕ) : ℝ) * t.val) 1 := by
  rw [show (fun g : ℕ → ℝ => ∑ i : Fin (n+1), g i) =
      (fun g : Fin (n+1) → ℝ => ∑ i, g i) ∘ (fun g : ℕ → ℝ => fun i : Fin (n+1) => g i)
      from rfl,
    ← Measure.map_map (by fun_prop) (Measurable.of_eval fun i => measurable_pi_apply i.val),
    positiveSpikeInput_map_fin]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    gammaMeasure_map_sum_pi (fun _ : Fin (n+1) => t.val) (fun _ => t.property) zero_lt_one

theorem positiveSpikeProcess_row (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) (n : ℕ) :
    (positiveSpikeProcess t scale c : Measure Array).map (fun a => a n) =
      (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1))) := by
  change ((positiveSpikeInput t).map (positiveSpikeArray scale c)).map (fun a => a n) = _
  rw [Measure.map_map (measurable_pi_apply n) (measurable_positiveSpikeArray scale c),
    positiveSpikeGammaRowLaw_coe, ← positiveSpikeInput_map_sum t n,
    Measure.map_map (g := fun x : ℝ => positiveSpikeRow n c (Real.toNNReal ((scale : ℝ) * x)))
      (f := fun g : ℕ → ℝ => ∑ i : Fin (n+1), g i)
      ((continuous_positiveSpikeRow n c).measurable.comp
        (measurable_const.mul measurable_id).real_toNNReal) (by fun_prop)]
  rfl

theorem positiveSpikeInput_ae_average (t : PositiveTheta) :
    ∀ᵐ g ∂positiveSpikeInput t,
      Tendsto (fun n : ℕ => (∑ i : Fin (n+1), g i) / ((n+1 : ℕ) : ℝ))
        atTop (𝓝 t.val) := by
  have heval (n : ℕ) : MeasurePreserving (fun g : ℕ → ℝ => g n)
      (positiveSpikeInput t) (gammaMeasure t.val 1) :=
    ⟨measurable_pi_apply n, positiveSpikeInput_map_eval t n⟩
  have hint : Integrable (fun g : ℕ → ℝ => g 0) (positiveSpikeInput t) :=
    (heval 0).integrable_comp_of_integrable
      (integrable_id_gammaMeasure t.property zero_lt_one)
  have hmean : (∫ g, g 0 ∂positiveSpikeInput t) = t.val := by
    have h := integral_map (φ := fun g : ℕ → ℝ => g 0) (f := fun x : ℝ => x)
      (μ := positiveSpikeInput t) (measurable_pi_apply 0).aemeasurable
      measurable_id.aestronglyMeasurable
    rw [positiveSpikeInput_map_eval,
      integral_id_gammaMeasure t.property zero_lt_one, div_one] at h
    exact h.symm
  have hident (n : ℕ) : IdentDistrib (fun g : ℕ → ℝ => g n)
      (fun g : ℕ → ℝ => g 0) (positiveSpikeInput t) (positiveSpikeInput t) := by
    refine ⟨(measurable_pi_apply n).aemeasurable,
      (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [positiveSpikeInput_map_eval, positiveSpikeInput_map_eval]
  have havg := strong_law_ae_real (fun n (g : ℕ → ℝ) => g n) hint
    (fun i j hij => (positiveSpikeInput_iIndepFun t).indepFun hij) hident
  rw [hmean] at havg
  filter_upwards [havg] with g hg
  simpa only [Function.comp_def, Fin.sum_univ_eq_sum_range] using
    hg.comp (tendsto_add_atTop_nat 1)

theorem measurableSet_ovLimit_const (ω : Omega) :
    MeasurableSet {a : Array | OVLimit a ω} := by
  simp_rw [OVLimit, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun k => ?_).inter
    ((MeasurableSet.iInter fun k => ?_).inter (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_tendsto_fun (fun n => measurable_alphaPlusAt n k) measurable_const
  · exact measurableSet_tendsto_fun (fun n => measurable_alphaMinusAt n k) measurable_const
  · exact measurableSet_tendsto_fun measurable_gamma1At measurable_const
  · exact measurableSet_tendsto_fun measurable_deltaAt measurable_const

theorem positiveSpikeProcess_ae_ovLimit (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Array),
      OVLimit a (positiveSpikeOmega (scale * ⟨t.val, t.property.le⟩) c) := by
  change ∀ᵐ a ∂(positiveSpikeInput t).map (positiveSpikeArray scale c), _
  rw [ae_map_iff (measurable_positiveSpikeArray scale c).aemeasurable
    (measurableSet_ovLimit_const _)]
  filter_upwards [positiveSpikeInput_ae_pos t, positiveSpikeInput_ae_average t] with g hpos havg
  apply ovLimit_positiveSpikeRow c _ (scale * ⟨t.val, t.property.le⟩)
  have heq (n : ℕ) :
      ((Real.toNNReal ((scale : ℝ) * ∑ i : Fin (n+1), g i) : ℝ≥0) : ℝ) /
          ((n+1 : ℕ) : ℝ) =
        (scale : ℝ) * ((∑ i : Fin (n+1), g i) / ((n+1 : ℕ) : ℝ)) := by
    have hsum : 0 ≤ (scale : ℝ) * ∑ i : Fin (n+1), g i :=
      mul_nonneg scale.property (Finset.sum_nonneg fun i _ => (hpos i).le)
    rw [Real.coe_toNNReal _ hsum]
    ring
  change Tendsto _ atTop (𝓝 ((scale : ℝ) * t.val))
  simpa only [heq] using havg.const_mul (scale : ℝ)

end OrbitalBeta.Foundations
