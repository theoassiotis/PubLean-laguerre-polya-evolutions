module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangleRanks

/-! The previously checked analytic rectangle limit now consumes the actual
absorbed scalar CDF. The source chamber supplies uniform small right windows. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

private theorem eventually_rank_windows_separated {κ : Type*} {m : ℕ}
    (r : Fin m → κ) (q : ℝ → κ → ℝ) (hC : ∀ j, Continuous (fun k => q k j))
    (hStrict : StrictMono (q 0 ∘ r)) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ i j, i < j → q k (r i) < q 0 (r j) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i < j
  · have hlim : Tendsto (fun k => q k (r i)) (𝓝[>] 0) (𝓝 (q 0 (r i))) :=
      ((hC (r i)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (hlim.eventually (gt_mem_nhds (hStrict hij))).mono fun _ hn _ => hn
  · exact Eventually.of_forall fun _ h => (hij h).elim

private theorem eventually_rightShift_mem_of_open {ι : Type*} [Finite ι] {I : Set ℝ}
    (hI : IsOpen I) (x : ι → ℝ) (hx : ∀ i, x i ∈ I) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ i, x i + k ∈ I := by
  apply eventually_all.mpr
  intro i
  have hC : Continuous (fun k : ℝ => x i + k) := continuous_const.add continuous_id
  have hlim : Tendsto (fun k : ℝ => x i + k) (𝓝[>] 0) (𝓝 (x i)) := by
    simpa only [add_zero] using
      (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.eventually (hI.mem_nhds (hx i))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- The actual full absorbed CDF discharges the mixed rectangle premise of
the source positivity proof on a strictly interlacing chamber. The analytic
kernel jet and duality identities are given in their exact local hypotheses. -/
theorem absorbedBlockDensity_nonneg_of_local_rows
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) (t : ℝ≥0)
    (p phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I)
    (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hStart : StrictMono (Sum.elim x y ∘ r))
    (hTerminal : StrictMono (Sum.elim xp yp ∘ r))
    (hMy : ∀ i, 0 < mhat (y i)) (hMyp : ∀ i, 0 < mhat (yp i))
    (hD : ∀ i j, BlockFormula.DCDF (F.absorbedRealCDF t) mhat (y i) (yp j) = phat (y i) (yp j))
    (hX : ∀ i j, HasDerivAt (F.absorbedRealCDF t (x i)) (p (x i) (xp j)) (xp j))
    (hY : ∀ i j, HasDerivAt (F.absorbedRealCDF t (y i)) (p (y i) (xp j)) (xp j))
    (hYnear : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ i j,
      HasDerivAt (F.absorbedRealCDF t (y i + k)) (p (y i + k) (xp j)) (xp j))
    (hP : ∀ i j, DifferentiableAt ℝ (fun z => p z (xp j)) (y i))
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F.absorbedRealCDF t z (yp j)) (y i)) :
    0 ≤ diffusionBlockDensity (fun i j => flowRankShift (fun k => (r.symm k).val) (.inl i) (.inr j))
      p (F.absorbedRealCDF t) phat mhat x xp y yp := by
  apply diffusionBlockDensity_nonneg_of_mixed_rectangles
    (flowRankShift (fun k => (r.symm k).val)) p (F.absorbedRealCDF t) phat mhat x xp y yp
    hMy hMyp hD hX hY hYnear hP hF
  have hSepS : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ i j, i < j →
      Sum.elim x (fun j => y j + k) (r i) < Sum.elim x y (r j) := by
    let q (k : ℝ) := Sum.elim x (fun j => y j + k)
    have hC (i : Fin nx ⊕ Fin ny) : Continuous (fun k => q k i) := by
      cases i <;> simp only [q,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
    have h0 : q 0 = Sum.elim x y := by
      funext i
      cases i <;> simp only [q,Sum.elim_inl,Sum.elim_inr,add_zero]
    simpa only [h0] using eventually_rank_windows_separated r q hC (h0 ▸ hStart)
  have hSepT : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j, i < j →
      Sum.elim (fun j => xp j + h) yp (r i) < Sum.elim xp yp (r j) := by
    let q (h : ℝ) := Sum.elim (fun j => xp j + h) yp
    have hC (i : Fin nx ⊕ Fin ny) : Continuous (fun h => q h i) := by
      cases i <;> simp only [q,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
    have h0 : q 0 = Sum.elim xp yp := by
      funext i
      cases i <;> simp only [q,Sum.elim_inl,Sum.elim_inr,add_zero]
    simpa only [h0] using eventually_rank_windows_separated r q hC (h0 ▸ hTerminal)
  filter_upwards [hSepS,eventually_rightShift_mem_of_open R.isOpen y hy,self_mem_nhdsWithin]
    with k hk hki hposk
  filter_upwards [hSepT,eventually_rightShift_mem_of_open R.isOpen xp hxp,self_mem_nhdsWithin]
    with h hh hhi hposh
  let X (i : Fin nx) : I := ⟨x i,hx i⟩
  let L (i : Fin ny) : I := ⟨y i,hy i⟩
  let U (i : Fin ny) : I := ⟨y i + k,hki i⟩
  have hYSep (i j : Fin m) (hij : i < j) : Sum.elim X U (r i) < Sum.elim X L (r j) := by
    have hE := hk i j hij
    change (Sum.elim X U (r i)).val < (Sum.elim X L (r j)).val
    cases hi : r i <;> cases hj : r j <;>
      simpa only [hi,hj,Sum.elim_inl,Sum.elim_inr,X,L,U] using hE
  exact (F.absorbedRealCDFRectangle_det_mem_Icc_of_rank_separation R hc hnull t r X L U xp
    (fun j => xp j + h) yp (fun _ => le_add_of_nonneg_right hposh.le) (fun _ => le_add_of_nonneg_right hposk.le)
    hYSep (fun _ _ hij => (hh _ _ hij).le) hxp hhi hyp).1

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
