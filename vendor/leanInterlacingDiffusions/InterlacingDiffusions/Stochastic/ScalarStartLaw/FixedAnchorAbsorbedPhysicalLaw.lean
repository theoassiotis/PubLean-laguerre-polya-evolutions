module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedCoalescingCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedScaleTransport

/-! The conservative finite compact absorption law of the original scalar
coefficients under (R), and its exact coalescing CDF determinant. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The original compact scalar diffusion, frozen at a spatial endpoint
after a hit, together with its full scalar and coalescing laws. -/
structure RegularCompactAbsorbedFamily
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u : ℝ) where
  path : ι → ℝ → ℝ≥0 → Ω → ℝ
  adapted : ∀ i x, StronglyAdapted ℱ (path i x)
  continuous_path : ∀ i x ω, Continuous (fun t => path i x t ω)
  initial : ∀ i x ω, path i x 0 ω = x
  support : ∀ i x, x ∈ Icc l u → ∀ t ω, path i x t ω ∈ Icc l u
  frozen : ∀ i x r ω, path i x r ω ∉ Ioo l u → ∀ t ≥ r, path i x t ω = path i x r ω
  genuine_prefix : ∀ i x, l < x → x < u → ∀ T : ℝ≥0, 0 < T →
    ∃ S : ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
        (fun z => Real.sqrt (2 * a z)) b l u x T,
      (∀ ω t, t ≤ T →
        path i x t ω = S.path (min (scalarInteriorExit S.path l u T ω) t) ω) ∧
      ∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (D : ℝ)
  fullLaw : ℝ≥0 → ℝ → Measure ℝ
  fullLaw_probability : ∀ t x, IsProbabilityMeasure (fullLaw t x)
  fullLaw_eq : ∀ i x t, fullLaw t x = Measure.map (path i x t) P
  coalescingCDF : ∀ n (j : Fin n ↪ ι) (x v : Fin n → ℝ) (T : ℝ≥0),
    Monotone x → Monotone v →
    coalescingCDFDet (fullScalarCDF fullLaw T) x v =
      P.real (coalescingThresholdEvent (coalescingPaths (fun i => path (j i) (x i)) T) v)

/-- On a common independent Brownian basis, exact (R) on an enclosing
strip gives the originally parameterized conservative compact absorbing
diffusion. The full CDF uses every endpoint atom and permits all ordered
real thresholds. -/
theorem exists_regularCompactAbsorbedFamily
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (i₀ : ι) {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l u C c : ℝ) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hc : c ∈ I) (hI : Icc A C ⊆ I) :
    Nonempty (RegularCompactAbsorbedFamily P B hB ℱ hBa hind a b l u) := by
  obtain ⟨M⟩ := exists_regular_scale_model R A C c (hAl.trans (hlu.trans huC)) hI hc
  let s := scalarScalePrimitive a b c 1
  let Z (i : ι) (z : ℝ) := (exists_global_scalar_bounded
    (hB i) ℱ (hBa i) (hind i) (fun N _ => hNull N)
    M.noise M.L M.D M.lip M.bound z).some
  obtain ⟨g,hgc,hgm,hgs,hgEq⟩ :=
    M.exists_ordered_absorbed_readout R hc hI hAl.le hlu.le huC.le
  let f := invFun g
  have hgf (x : ℝ) : g (f x) = x := rightInverse_invFun hgs x
  have hfg (z : ℝ) : f (g z) = z := leftInverse_invFun hgm.injective z
  have hfm : Monotone f := by
    intro x y hxy
    apply hgm.le_iff_le.mp
    rwa [hgf,hgf]
  have hSeg : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hI
  have hℓ := hSeg (left_mem_Icc.mpr hlu.le)
  have hU := hSeg (right_mem_Icc.mpr hlu.le)
  have hm := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
  have hsMem (x : ℝ) (hx : x ∈ Icc l u) : s x ∈ Icc (s l) (s u) :=
    ⟨hm.monotoneOn hℓ (hSeg hx) hx.1,hm.monotoneOn (hSeg hx) hU hx.2⟩
  have hgScale (x : ℝ) (hx : x ∈ Icc l u) : g (s x) = x :=
    (hgEq (hsMem x hx)).trans (M.inverse_scale_on_segment R hc hI hAl.le hlu.le huC.le x hx)
  have hfScale (x : ℝ) (hx : x ∈ Icc l u) : f x = s x :=
    (congrArg f (hgScale x hx).symm).trans (hfg (s x))
  have hgL : g (s l) = l := hgScale l (left_mem_Icc.mpr hlu.le)
  have hgU : g (s u) = u := hgScale u (right_mem_Icc.mpr hlu.le)
  let V := globalScalarAbsorbedPath M.lip Z (s l) (s u)
  let X := fun i x t ω => g (V i (f x) t ω)
  let Q := globalScalarAbsorbedFullLaw M.lip Z (s l) (s u) i₀
  let q := fun t x => Measure.map g (Q t (f x))
  refine ⟨{
    path := X
    adapted := fun i x t => hgc.comp_stronglyMeasurable
      (globalScalarAbsorbedPath_stronglyAdapted M.lip Z (s l) (s u) i (f x) t)
    continuous_path := fun i x ω => hgc.comp
      (globalScalarAbsorbedPath_continuous M.lip Z (s l) (s u) i (f x) ω)
    initial := ?_
    support := ?_
    frozen := ?_
    genuine_prefix := ?_
    fullLaw := q
    fullLaw_probability := fun _ _ => inferInstance
    fullLaw_eq := ?_
    coalescingCDF := ?_ }⟩
  · intro i x ω
    change g (globalScalarAbsorbedPath M.lip Z (s l) (s u) i (f x) 0 ω) = x
    rw [globalScalarAbsorbedPath_initial,hgf]
  · intro i x hx t ω
    have h0 : (Z i (f x)).path 0 ω ∈ Icc (s l) (s u) := by
      rw [(Z i (f x)).initial,hfScale x hx]
      exact hsMem x hx
    obtain ⟨hl,hu⟩ := compactAbsorb_mem_Icc_of_initial_mem (Z i (f x)).path (s l) (s u) ω
      ((Z i (f x)).continuous_path ω) h0 t
    exact ⟨hgL ▸ (hgm.monotone hl),hgU ▸ (hgm.monotone hu)⟩
  · intro i x r ω hOut t hrt
    let S := (Z i (f x)).path
    have hDead : compactAbsorb S (s l) (s u) r ω ∉ Ioo (s l) (s u) := by
      intro hAlive
      apply hOut
      exact ⟨hgL ▸ hgm hAlive.1,hgU ▸ hgm hAlive.2⟩
    have hShift := compactAbsorb_timeShift S (s l) (s u) r (t-r) ω
      ((Z i (f x)).continuous_path ω)
    rw [add_tsub_cancel_of_le hrt,ite_eq_right hDead] at hShift
    exact congrArg g hShift
  · intro i x hlx hxu T hT
    have hx : x ∈ Icc l u := ⟨hlx.le,hxu.le⟩
    obtain ⟨S,hW,D,hD⟩ := M.toAbsorbedAtAnchor R hc hI x hAl hlx hxu huC T hT
      (Z i (s x)) g hgEq
    refine ⟨S,?_,D,hD⟩
    intro ω t ht
    change g (compactAbsorb (Z i (f x)).path (s l) (s u) t ω) = _
    rw [hfScale x hx]
    exact hW ω t ht
  · intro i x t
    have hQ := globalScalarAbsorbedFullLaw_eq_of_driver M.lip Z (s l) (s u) M.bound i₀ i t (f x)
    change Measure.map g (globalScalarAbsorbedFullLaw M.lip Z (s l) (s u) i₀ t (f x)) = _
    rw [hQ,globalScalarAbsorbedFullLaw,
      Measure.map_map hgc.measurable (((globalScalarAbsorbedPath_stronglyAdapted
        M.lip Z (s l) (s u) i (f x) t).mono (ℱ.le t)).measurable)]
    rfl
  · intro n j x v T hx hv
    let x' := f ∘ x
    let v' := f ∘ v
    let Y := fun i => V (j i) (x' i)
    have hScale := coalescingCDFDet_eq_compactAbsorbedScale M.lip M.bound Z
      hPaths hVector hNull (s l) (s u) i₀ j x' v' T (hfm.comp hx) (hfm.comp hv)
    have hCDF (x v : ℝ) : fullScalarCDF q T x v = fullScalarCDF Q T (f x) (f v) := by
      rw [fullScalarCDF,fullScalarCDF,Measure.real,Measure.real]
      change ((Measure.map g (Q T (f x))) (Iic v)).toReal = _
      rw [Measure.map_apply hgc.measurable measurableSet_Iic]
      have hPre : g ⁻¹' Iic v = Iic (f v) := by
        ext y
        change g y ≤ v ↔ y ≤ f v
        have he : g y ≤ g (f v) ↔ y ≤ f v := hgm.le_iff_le
        rwa [hgf] at he
      rw [hPre]
    have hdet : coalescingCDFDet (fullScalarCDF q T) x v =
        coalescingCDFDet (fullScalarCDF Q T) x' v' := by
      apply congrArg Matrix.det
      ext i j
      simp only [coalescingCDFMatrix, hCDF, x', v', Function.comp_apply]
    have hEvent : coalescingThresholdEvent (coalescingPaths (fun i => X (j i) (x i)) T) v =
        coalescingThresholdEvent (coalescingPaths Y T) v' := by
      ext ω
      have hgCoal := coalescingPaths_apply_injective g hgm.injective Y T ω
      change (∀ i, coalescingPaths (fun i t ω => g (Y i t ω)) T ω i ≤ v i) ↔
        ∀ i, coalescingPaths Y T ω i ≤ f (v i)
      rw [hgCoal]
      refine forall_congr' (fun i => ?_)
      have he : g (coalescingPaths Y T ω i) ≤ g (f (v i)) ↔
          coalescingPaths Y T ω i ≤ f (v i) := hgm.le_iff_le
      rwa [hgf] at he
    rw [hdet,hEvent]
    exact hScale

/-- Starting at either compact endpoint gives a Dirac law at every time. -/
theorem RegularCompactAbsorbedFamily.fullLaw_eq_dirac_of_notMem
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {l u : ℝ}
    (F : RegularCompactAbsorbedFamily P B hB ℱ hBa hind a b l u)
    (i : ι) (t : ℝ≥0) (x : ℝ) (hx : x ∉ Ioo l u) : F.fullLaw t x = Measure.dirac x := by
  have he : F.path i x t = fun _ => x := by
    funext ω
    have hOut : F.path i x 0 ω ∉ Ioo l u := (F.initial i x ω).symm ▸ hx
    exact (F.frozen i x 0 ω hOut t zero_le).trans (F.initial i x ω)
  rw [F.fullLaw_eq i, he, Measure.map_const,measure_univ,one_smul]

/-- The actual constructed Brownian basis discharges all driver hypotheses
for the compact physical result. The only diffusion assumption is (R) on
the enclosing strip. -/
theorem exists_constructed_regularCompactAbsorbedFamily
    (ι : Type*) [Fintype ι] (i₀ : ι) {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I)
    (A l u C c : ℝ) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hc : c ∈ I) (hI : Icc A C ⊆ I) :
    let P := constructedBrownianDriverMeasure ι
    let _ : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability ι
    let driver := constructedBrownianDriver ι
    let ℱ := constructedBrownianDriverFiltration ι
    let h := constructedBrownianDrivers_contract ι
    Nonempty (RegularCompactAbsorbedFamily P driver h.1 ℱ h.2.1 h.2.2.1 a b l u) := by
  dsimp only
  have := constructedBrownianDriverMeasure_probability ι
  let h := constructedBrownianDrivers_contract ι
  exact exists_regularCompactAbsorbedFamily h.1 _ h.2.1 h.2.2.1
    (constructedBrownianDrivers_iIndepFun_paths ι) (constructedBrownianDrivers_vector_increment_indep ι)
    h.2.2.2.2.2 i₀ R A l u C c hAl hlu huC hc hI

end InterlacingDiffusions.Stochastic.ScalarStartLaw
