module

public import GLNSpde.Finite.MatrixGLSpectralReferenceCompact

/-! Measurable increasing compact-control events for the canonical strict
reference. Their bad probabilities tend to zero under every finite strict
path measure, in particular the actual canonical `strictLogPathLaw`. -/

@[expose] public section
open Filter Set MeasureTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology
namespace GLNSpde
open Draft

noncomputable def matrixUnscaledReferencePath {n : ℕ} (Y : Path (StrictY n)) : Path (Fin n → ℝ) :=
  ⟨matrixUnscaledReferenceRow Y,matrixUnscaledReferenceRow_continuous Y⟩

theorem continuous_matrixUnscaledReferencePath {n : ℕ} :
    Continuous (matrixUnscaledReferencePath (n := n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  have hv : Continuous (fun q : Path (StrictY n) × Time => (q.1 (4*q.2)).val i.rev) :=
    (continuous_apply i.rev).comp (continuous_subtype_val.comp
      (continuous_eval.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))))
  exact Real.continuous_exp.comp (hv.add (by fun_prop))

theorem isOpen_matrixSpectralReferenceDomain (n m : ℕ) :
    IsOpen (matrixSpectralReferenceDomain n m) := by
  have hs : IsOpen {z : Fin n → ℝ | (∑ i, z i) < (m:ℝ)+1} :=
    isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hp : IsOpen {z : Fin n → ℝ | ∀ i, spectralChartFloor m < z i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hg : IsOpen {z : Fin n → ℝ | ∀ i j, i ≠ j → spectralChartFloor m < |z i-z j|} := by
    simp only [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt (continuous_const : Continuous (fun _ : Fin n → ℝ => spectralChartFloor m))
      (((continuous_apply i).sub (continuous_apply j)).abs)

  simpa only [matrixSpectralReferenceDomain,setOf_and] using hs.inter (hp.inter hg)

theorem matrixSpectralReferenceDomain_mono (n : ℕ) : Monotone (matrixSpectralReferenceDomain n) := by
  intro m k hmk z hz
  have hr : (m:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hmk 1
  have hf : spectralChartFloor k ≤ spectralChartFloor m := one_div_le_one_div_of_le (by positivity) hr
  exact ⟨hz.1.trans_le hr,fun i => hf.trans_lt (hz.2.1 i),fun i j hij => hf.trans_lt (hz.2.2 i j hij)⟩

/-- The precise reference control event sufficient for the actual matrix
compact clock to equal the full original finite horizon. -/
def matrixSpectralReferenceGood (n m : ℕ) (T : Time) : Set (Path (StrictY n)) :=
  {Y | ∀ t ≤ T, matrixUnscaledReferenceRow Y t ∈ matrixSpectralReferenceDomain n m}

theorem isOpen_matrixSpectralReferenceGood (n m : ℕ) (T : Time) :
    IsOpen (matrixSpectralReferenceGood n m T) := by
  have he : matrixSpectralReferenceGood n m T = matrixUnscaledReferencePath ⁻¹'
      {p : Path (Fin n → ℝ) | MapsTo p (Icc 0 T) (matrixSpectralReferenceDomain n m)} := by
    ext Y
    constructor
    · intro h t ht
      exact h t ht.2
    · intro h t ht
      exact h ⟨bot_le,ht⟩
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_matrixSpectralReferenceDomain n m)).preimage
    continuous_matrixUnscaledReferencePath

theorem matrixSpectralReferenceGood_mono (n : ℕ) (T : Time) :
    Monotone (fun m => matrixSpectralReferenceGood n m T) := by
  intro m k hmk Y hY t ht
  exact matrixSpectralReferenceDomain_mono n hmk (hY t ht)

/-- The reference bad-event probability vanishes. This uniform law estimate
allows the separate fixed-stratum same-driver couplings to exhaust the actual
matrix clocks, even though the constructed reference may depend on the stratum. -/
theorem matrixSpectralReferenceBad_probability_tendsto_zero {n : ℕ}
    (μ : Measure (Path (StrictY n))) [IsFiniteMeasure μ] (T : Time) :
    Tendsto (fun m => μ (matrixSpectralReferenceGood n m T)ᶜ) atTop (𝓝 0) := by
  have hnull : (⋂ m, (matrixSpectralReferenceGood n m T)ᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro Y hY
    obtain ⟨m,hm⟩ := (matrixUnscaledReferenceRow_eventually_bounded Y T).exists
    exact (mem_iInter.mp hY m) hm
  have hh := tendsto_measure_iInter_atTop
    (fun m => (isOpen_matrixSpectralReferenceGood n m T).measurableSet.compl.nullMeasurableSet)
    (fun m k hmk => Set.compl_subset_compl.mpr (matrixSpectralReferenceGood_mono n T hmk))
    ⟨0,measure_ne_top μ _⟩
  simpa only [hnull,measure_empty,Function.comp_def] using hh

end GLNSpde
