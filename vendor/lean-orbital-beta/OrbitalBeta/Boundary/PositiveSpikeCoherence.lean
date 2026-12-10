module

public import OrbitalBeta.Foundations.PositiveSpikeProcess
public import OrbitalBeta.Foundations.PositiveSpikeGamma
public import OrbitalBeta.Boundary.ConditionalArrayLaw
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Finite-prefix factorization for the explicit positive-spike Gamma process. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators NNReal ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- Pack the successive partial Gamma sums into the finite row prefix. -/
def positiveSpikeFinitePrefix (scale : ℝ≥0) (c : ℝ) :
    (N : ℕ) → (Fin N → ℝ) → OrbitalPrefix N
  | 0, _ => ()
  | N+1, g => (positiveSpikeFinitePrefix scale c N (fun i => g i.castSucc),
      positiveSpikeRow N c (Real.toNNReal ((scale : ℝ) * ∑ i, g i)))

theorem measurable_positiveSpikeFinitePrefix (scale : ℝ≥0) (c : ℝ) :
    ∀ N, Measurable (positiveSpikeFinitePrefix scale c N) := by
  intro N
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
      exact (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.castSucc)).prodMk
        ((continuous_positiveSpikeRow N c).measurable.comp
          (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)).real_toNNReal)

theorem positiveSpikeFinitePrefix_restrict (scale : ℝ≥0) (c : ℝ) (g : ℕ → ℝ) :
    ∀ N, positiveSpikeFinitePrefix scale c N (fun i => g i) =
      arrayRowsPrefix N (positiveSpikeArray scale c g) := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
      change (positiveSpikeFinitePrefix scale c N (fun i => g i), _) = _
      rw [ih]
      rfl

theorem positiveSpikeProcess_prefix (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) (n : ℕ) :
    Measure.map (arrayPrefix n) (positiveSpikeProcess t scale c : Measure Array) =
      (Measure.pi (fun _ : Fin (n+1) => gammaMeasure t.val 1)).map
        (positiveSpikeFinitePrefix scale c (n+1)) := by
  change ((positiveSpikeInput t).map (positiveSpikeArray scale c)).map (arrayPrefix n) = _
  rw [Measure.map_map (measurable_arrayPrefix n) (measurable_positiveSpikeArray scale c)]
  have heq : (arrayPrefix n ∘ positiveSpikeArray scale c) =
      positiveSpikeFinitePrefix scale c (n+1) ∘ (fun g : ℕ → ℝ => fun i : Fin (n+1) => g i) := by
    funext g
    exact (positiveSpikeFinitePrefix_restrict scale c g (n+1)).trans
      (arrayRowsPrefix_succ_eq n _ ) |>.symm
  rw [heq, ← Measure.map_map (measurable_positiveSpikeFinitePrefix scale c (n+1))
    (Measurable.of_eval fun i => measurable_pi_apply i.val), positiveSpikeInput_map_fin]

/-- Append one Gamma increment, reading the preceding amplitude from its
actual top row. This is meaningful also at zero scale. -/
def positiveSpikeAppend (n : ℕ) (scale : ℝ≥0) (c : ℝ)
    (q : OrbitalPrefix (n+1) × ℝ) : OrbitalPrefix (n+2) :=
  (q.1, positiveSpikeRow (n+1) c
    (Real.toNNReal (q.1.2.val 0 - c + (scale : ℝ) * q.2)))

theorem measurable_positiveSpikeAppend (n : ℕ) (scale : ℝ≥0) (c : ℝ) :
    Measurable (positiveSpikeAppend n scale c) := by
  exact measurable_fst.prodMk ((continuous_positiveSpikeRow (n+1) c).measurable.comp
    (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_snd.comp measurable_fst))).sub measurable_const |>.add
        (measurable_const.mul measurable_snd)).real_toNNReal)

theorem positiveSpikeFinitePrefix_append (n : ℕ) (scale : ℝ≥0) (c : ℝ)
    (g : Fin (n+2) → ℝ) (hg : ∀ i, 0 ≤ g i) :
    positiveSpikeFinitePrefix scale c (n+2) g =
      positiveSpikeAppend n scale c
        (positiveSpikeFinitePrefix scale c (n+1) (fun i => g i.castSucc), g (Fin.last (n+1))) := by
  apply Prod.ext
  · rfl
  · change positiveSpikeRow (n+1) c _ = positiveSpikeRow (n+1) c _
    apply congrArg (positiveSpikeRow (n+1) c)
    apply congrArg Real.toNNReal
    change (scale : ℝ) * ∑ i, g i =
      (positiveSpikeRow n c (Real.toNNReal
        ((scale : ℝ) * ∑ i : Fin (n+1), g i.castSucc))).val 0 - c +
          (scale : ℝ) * g (Fin.last (n+1))
    have hs : 0 ≤ (scale : ℝ) * ∑ i : Fin (n+1), g i.castSucc :=
      mul_nonneg scale.property (Finset.sum_nonneg fun i _ => hg i.castSucc)
    rw [positiveSpikeRow_zero, Real.coe_toNNReal _ hs, Fin.sum_univ_castSucc]
    ring

theorem positiveSpikeProcess_prefix_succ (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) (n : ℕ) :
    Measure.map (arrayPrefix (n+1)) (positiveSpikeProcess t scale c : Measure Array) =
      ((Measure.map (arrayPrefix n) (positiveSpikeProcess t scale c : Measure Array)).prod
        (gammaMeasure t.val 1)).map (positiveSpikeAppend n scale c) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have hprefix (g : ℕ → ℝ) (k : ℕ) :
      arrayPrefix k (positiveSpikeArray scale c g) =
        positiveSpikeFinitePrefix scale c (k+1) (fun i => g i) :=
    ((positiveSpikeFinitePrefix_restrict scale c g (k+1)).trans
      (arrayRowsPrefix_succ_eq k _)).symm
  have hjoint : (positiveSpikeInput t).map (fun g =>
      (arrayPrefix n (positiveSpikeArray scale c g), g (n+1))) =
      (Measure.map (arrayPrefix n) (positiveSpikeProcess t scale c : Measure Array)).prod
        (gammaMeasure t.val 1) := by
    rw [positiveSpikeProcess_prefix]
    simp_rw [hprefix]
    calc
      _ = ((positiveSpikeInput t).map (fun g : ℕ → ℝ =>
          ((fun i : Fin (n+1) => g i), g (n+1)))).map
            (Prod.map (positiveSpikeFinitePrefix scale c (n+1)) id) := by
        rw [Measure.map_map (g := Prod.map (positiveSpikeFinitePrefix scale c (n+1)) id)
          (f := fun g : ℕ → ℝ => ((fun i : Fin (n+1) => g i), g (n+1)))
          (by exact (measurable_positiveSpikeFinitePrefix scale c (n+1)).prodMap measurable_id)
          (by fun_prop)]
        rfl
      _ = _ := by
        rw [positiveSpikeInput_map_fin_next, ← Measure.map_prod_map _ _
          (measurable_positiveSpikeFinitePrefix scale c (n+1)) measurable_id, Measure.map_id]
  rw [← hjoint]
  change ((positiveSpikeInput t).map (positiveSpikeArray scale c)).map (arrayPrefix (n+1)) = _
  rw [Measure.map_map (measurable_arrayPrefix (n+1)) (measurable_positiveSpikeArray scale c),
    Measure.map_map (g := positiveSpikeAppend n scale c)
      (f := fun g : ℕ → ℝ => (arrayPrefix n (positiveSpikeArray scale c g), g (n+1)))
      (measurable_positiveSpikeAppend n scale c)
      (((measurable_arrayPrefix n).comp (measurable_positiveSpikeArray scale c)).prodMk
        (measurable_pi_apply (n+1)))]
  apply Measure.map_congr
  filter_upwards [positiveSpikeInput_ae_pos t] with g hg
  simp only [Function.comp_def, hprefix]
  exact positiveSpikeFinitePrefix_append n scale c (fun i => g i) (fun i => (hg i).le)

def positiveSpikeGammaMap (n : ℕ) (scale : ℝ≥0) (c : ℝ) (r : ℝ) : Row (n+1) :=
  positiveSpikeRow n c (Real.toNNReal ((scale : ℝ) * r))

theorem measurable_positiveSpikeGammaMap (n : ℕ) (scale : ℝ≥0) (c : ℝ) :
    Measurable (positiveSpikeGammaMap n scale c) :=
  (continuous_positiveSpikeRow n c).measurable.comp
    (measurable_const.mul measurable_id).real_toNNReal

/-- The actual backward spike pair has the same joint law as a lower Gamma
mass together with one independent Gamma increment. -/
theorem positiveSpikeGamma_pair (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) (n : ℕ) :
    (dixonAnderson (.finite t) n ×ₖ Kernel.id) ∘ₘ
        (positiveSpikeGammaRowLaw t c scale (n+1) : Measure (Row (n+2))) =
      ((gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1).prod (gammaMeasure t.val 1)).map
        (fun z => (positiveSpikeGammaMap n scale c z.1,
          positiveSpikeGammaMap (n+1) scale c (z.1+z.2))) := by
  let ρ := gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1
  let D := dirichletWeights (n+2) t
  let f : ℝ × (Fin (n+2) → ℝ) → Row (n+1) × Row (n+2) :=
    fun z => (positiveSpikeGammaMap n scale c (z.1*(1-z.2 0)),
      positiveSpikeGammaMap (n+1) scale c z.1)
  have hf : Measurable f :=
    ((measurable_positiveSpikeGammaMap n scale c).comp (by fun_prop)).prodMk
      ((measurable_positiveSpikeGammaMap (n+1) scale c).comp measurable_fst)
  have htransport : (ρ.prod D).map f =
      ((gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1).prod (gammaMeasure t.val 1)).map
        (fun z => (positiveSpikeGammaMap n scale c z.1,
          positiveSpikeGammaMap (n+1) scale c (z.1+z.2))) := by
    rw [← gamma_dirichlet_map_complement_head t n,
      Measure.map_map
        (g := fun z : ℝ × ℝ => (positiveSpikeGammaMap n scale c z.1,
          positiveSpikeGammaMap (n+1) scale c (z.1+z.2)))
        (f := fun z : ℝ × (Fin (n+2) → ℝ) => (z.1*(1-z.2 0), z.1*z.2 0))
        (((measurable_positiveSpikeGammaMap n scale c).comp measurable_fst).prodMk
          ((measurable_positiveSpikeGammaMap (n+1) scale c).comp (by fun_prop))) (by fun_prop)]
    apply Measure.map_congr
    exact ae_of_all _ fun z => by
      dsimp only [f, Function.comp_def]
      exact Prod.ext rfl (congrArg (positiveSpikeGammaMap (n+1) scale c) (by ring))
  rw [← htransport]
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply hf (hS.prod hT), Measure.prod_apply (hf (hS.prod hT)),
    Measure.bind_apply (hS.prod hT) (Kernel.aemeasurable _), positiveSpikeGammaRowLaw_coe]
  change (∫⁻ b, ((dixonAnderson (.finite t) n ×ₖ Kernel.id) b) (S ×ˢ T)
    ∂ρ.map (positiveSpikeGammaMap (n+1) scale c)) = _
  rw [lintegral_map (Kernel.measurable_coe _ (hS.prod hT))
    (measurable_positiveSpikeGammaMap (n+1) scale c)]
  apply lintegral_congr_ae
  filter_upwards [gammaMeasure_ae_pos (((n+2 : ℕ) : ℝ)*t.val) 1] with r hr
  rw [Kernel.prod_apply_prod, Kernel.id_apply]
  change ((dixonAnderson (.finite t) n)
    (positiveSpikeRow (n+1) c (Real.toNNReal ((scale : ℝ)*r)))) S *
      (Measure.dirac (positiveSpikeGammaMap (n+1) scale c r)) T = _
  rw [dixonAnderson_finite_positiveSpikeRow]
  have heq : (fun w => positiveSpikeRow n c
      (positiveSpikeAmplitude n (Real.toNNReal ((scale : ℝ)*r)) w)) =
      (fun w => positiveSpikeGammaMap n scale c (r*(1-w 0))) := by
    funext w
    unfold positiveSpikeAmplitude positiveSpikeGammaMap
    apply congrArg (positiveSpikeRow n c)
    apply congrArg Real.toNNReal
    calc
      _ = ((scale : ℝ)*r)*(1-w 0) := by
        convert! congrArg (fun x : ℝ => x*(1-w 0))
          (Real.coe_toNNReal ((scale : ℝ)*r) (mul_nonneg scale.property hr.le))
      _ = _ := by ring
  rw [heq, Measure.map_apply
    (f := fun w : Fin (n+2) → ℝ => positiveSpikeGammaMap n scale c (r*(1-w 0)))
    ((measurable_positiveSpikeGammaMap n scale c).comp (by fun_prop)) hS]
  by_cases ht : positiveSpikeGammaMap (n+1) scale c r ∈ T
  · simp only [Measure.dirac_apply' _ hT, indicator_of_mem ht, Pi.one_apply, mul_one]
    congr 1
    ext w
    simp only [mem_preimage, mem_prod, f, ht, and_true]
  · simp only [Measure.dirac_apply' _ hT, indicator_of_notMem ht, mul_zero]
    have hempty : Prod.mk r ⁻¹' (f ⁻¹' (S ×ˢ T)) = ∅ := by
      ext w
      simp only [mem_preimage, mem_prod, f, ht, and_false, mem_empty_iff_false]
    rw [hempty, measure_empty]

/-- The full actual orbital Gamma-prefix laws satisfy the same forward
independent-increment recursion as the explicit process. -/
theorem positiveSpikeGammaPrefix_succ (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) (n : ℕ) :
    prefixMarginal (dixonAnderson (.finite t)) (positiveSpikeGammaRowLaw t c scale) (n+1) =
      ((prefixMarginal (dixonAnderson (.finite t)) (positiveSpikeGammaRowLaw t c scale) n).prod
        (gammaMeasure t.val 1)).map (positiveSpikeAppend n scale c) := by
  let K := dixonAnderson (.finite t)
  let κ := finiteOrbital K n
  let γ := gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1
  let η := gammaMeasure t.val 1
  let R : Kernel (Row (n+1) × Row (n+2)) (OrbitalPrefix (n+2)) := κ ∥ₖ Kernel.id
  let : IsProbabilityMeasure γ :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) t.property) zero_lt_one
  let : IsProbabilityMeasure η := isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have hsplit : finiteOrbital K (n+1) = R ∘ₖ (K n ×ₖ Kernel.id) := by
    dsimp only [R]
    rw [Kernel.parallelComp_comp_prod, Kernel.id_comp]
    rfl
  change finiteOrbital K (n+1) ∘ₘ
      (positiveSpikeGammaRowLaw t c scale (n+1) : Measure (Row (n+2))) =
    ((κ ∘ₘ (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1)))).prod η).map
      (positiveSpikeAppend n scale c)
  rw [hsplit, ← Measure.comp_assoc]
  rw [show (K n ×ₖ Kernel.id) ∘ₘ
      (positiveSpikeGammaRowLaw t c scale (n+1) : Measure (Row (n+2))) =
      (γ.prod η).map (fun z => (positiveSpikeGammaMap n scale c z.1,
        positiveSpikeGammaMap (n+1) scale c (z.1+z.2))) from
          positiveSpikeGamma_pair t scale c n]
  rw [Measure.prod_comp_left, Measure.map_comp _ _ (measurable_positiveSpikeAppend n scale c)]
  have hprod : (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1))).prod η =
      (γ.prod η).map (Prod.map (positiveSpikeGammaMap n scale c) id) := by
    rw [positiveSpikeGammaRowLaw_coe,
      ← Measure.map_prod_map _ _ (measurable_positiveSpikeGammaMap n scale c) measurable_id,
      Measure.map_id]
    rfl
  rw [hprod]
  rw [Measure.bind_map
    (f := fun z : ℝ × ℝ => (positiveSpikeGammaMap n scale c z.1,
      positiveSpikeGammaMap (n+1) scale c (z.1+z.2)))
    (g := R)
    ((((measurable_positiveSpikeGammaMap n scale c).comp measurable_fst).prodMk
      ((measurable_positiveSpikeGammaMap (n+1) scale c).comp (by fun_prop))).aemeasurable)
    (Kernel.aemeasurable R),
    Measure.bind_map
      (f := Prod.map (positiveSpikeGammaMap n scale c) id)
      (g := (κ ∥ₖ Kernel.id).map (positiveSpikeAppend n scale c))
      (((measurable_positiveSpikeGammaMap n scale c).prodMap measurable_id).aemeasurable)
      (Kernel.aemeasurable _)]
  apply Measure.bind_congr_right
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (gammaMeasure_ae_pos (((n+1 : ℕ) : ℝ)*t.val) 1)] with z hz
  dsimp only [R, Prod.map, id_eq]
  rw [Kernel.parallelComp_apply, Kernel.id_apply]
  rw [Kernel.map_apply _ (measurable_positiveSpikeAppend n scale c),
    Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac, Measure.prod_dirac,
    Measure.map_map (measurable_positiveSpikeAppend n scale c) measurable_prodMk_right]
  apply Measure.map_congr
  filter_upwards [finiteOrbital_top_ae K n (positiveSpikeGammaMap n scale c z.1)] with p hp
  apply Prod.ext
  · rfl
  · change positiveSpikeGammaMap (n+1) scale c (z.1+z.2) =
      positiveSpikeRow (n+1) c (Real.toNNReal (p.2.val 0-c+(scale : ℝ)*z.2))
    rw [hp]
    have hval : (positiveSpikeGammaMap n scale c z.1).val 0-c = (scale : ℝ)*z.1 := by
      change c + (Real.toNNReal ((scale : ℝ)*z.1) : ℝ) - c = _
      have hcoe := Real.coe_toNNReal ((scale : ℝ)*z.1) (mul_nonneg scale.property hz.le)
      linarith
    rw [hval]
    unfold positiveSpikeGammaMap
    congr 2
    ring

/-- Every finite prefix of the explicit iid Gamma-increment process is
exactly the actual backward orbital mixture of its Gamma top-row law. -/
theorem positiveSpikeProcess_prefix_eq (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ n, Measure.map (arrayPrefix n) (positiveSpikeProcess t scale c : Measure Array) =
      prefixMarginal (dixonAnderson (.finite t)) (positiveSpikeGammaRowLaw t c scale) n := by
  intro n
  induction n with
  | zero =>
      rw [prefixMarginal, finiteOrbitalMeasure, finiteOrbital,
        Measure.deterministic_comp_eq_map]
      have heq : arrayPrefix 0 =
          (fun b : Row 1 => ((), b)) ∘ (fun a : Array => a 0) := by
        funext a
        exact Prod.ext (Unit.ext _ _) (arrayPrefix_top 0 a)
      rw [heq, ← Measure.map_map (g := fun b : Row 1 => ((), b))
        (f := fun a : Array => a 0) (measurable_const.prodMk measurable_id)
        (measurable_pi_apply 0), positiveSpikeProcess_row]
  | succ n ih =>
      rw [positiveSpikeProcess_prefix_succ, ih, ← positiveSpikeGammaPrefix_succ]



theorem positiveSpikeProcess_coherent (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    Coherent (dixonAnderson (.finite t)) (positiveSpikeProcess t scale c) := by
  apply coherent_of_finiteOrbital_prefix
  intro n
  rw [positiveSpikeProcess_prefix_eq, positiveSpikeProcess_row]
  rfl

/-- Identification with the constructed coherent extension uses full prefix
laws, rather than merely agreement of row marginals. -/
theorem positiveSpikeProcess_eq_extension (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    positiveSpikeProcess t scale c =
      orbitalBetaExtension (.finite t) (positiveSpikeGammaRowLaw t c scale) :=
  orbitalBetaExtension_unique_prefix (.finite t) (positiveSpikeGammaRowLaw t c scale)
    (positiveSpikeGammaRowLaw_backward t c scale) (positiveSpikeProcess t scale c)
      (positiveSpikeProcess_prefix_eq t scale c)

end OrbitalBeta
