import GLNSpde.Entire.HuaPickrellReciprocalDriverGluing
import GLNSpde.Stochastic.BoundedLocalMartingale
import GLNSpde.Stochastic.GoodAmplitudeExit
import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Localize the continuous reciprocal-zero residual and its compensated
products for Proposition 1.8. The local-martingale tests remain inputs. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal Topology
open MatrixBougerol.RelativeNullAugmentation
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft

variable {Ω : Type} [MeasurableSpace Ω]

/-- The literal unstopped diagonal bracket used in the reciprocal-zero
martingale problem. The input is the physical signed volatility. -/
def reciprocalNoiseBracket {I : Type*} [DecidableEq I] (σ : I → Ω → Path ℝ)
    (i j : I) (t : Time) (w : Ω) : ℝ :=
  if i = j then timeIntegral (fun r => σ i w r * σ j w r) t else 0

omit [MeasurableSpace Ω] in
private theorem reciprocalNoiseBracket_eq_primitive {I : Type*} [DecidableEq I]
    (σ : I → Ω → Path ℝ) (i j : I) :
    reciprocalNoiseBracket σ i j =
      if i = j then adaptedTimePrimitive (fun t w => σ i w t * σ j w t) else 0 := by
  funext t w
  by_cases hij : i = j
  · simp only [reciprocalNoiseBracket, ite_eq_left hij, timeIntegral]
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (adaptedTimePrimitive_eq_integral (fun r w => σ i w r * σ j w r) w
      ((σ i w).continuous.mul (σ j w).continuous) t).symm
  · simp [reciprocalNoiseBracket, hij]

private theorem reciprocalNoiseBracket_a {I : Type*} [DecidableEq I]
    (F : Filtration Time (inferInstance : MeasurableSpace Ω)) (σ : I → Ω → Path ℝ)
    (hσ : ∀ i, StronglyAdapted F (fun t w => σ i w t)) (i j : I) :
    StronglyAdapted F (reciprocalNoiseBracket σ i j) := by
  rw [reciprocalNoiseBracket_eq_primitive]
  split_ifs with h
  · exact adaptedTimePrimitive_stronglyAdapted F _ (fun t => (hσ i t).mul (hσ j t))
  · exact fun _ => stronglyMeasurable_const

omit [MeasurableSpace Ω] in
private theorem reciprocalNoiseBracket_c {I : Type*} [DecidableEq I]
    (σ : I → Ω → Path ℝ) (i j : I) (w : Ω) :
    Continuous (fun t => reciprocalNoiseBracket σ i j t w) := by
  rw [reciprocalNoiseBracket_eq_primitive]
  split_ifs with h
  · have hc := (σ i w).continuous.mul (σ j w).continuous
    have he := funext (adaptedTimePrimitive_eq_integral (fun t w => σ i w t * σ j w t) w hc)
    change Continuous (fun t => adaptedTimePrimitive (fun t w => σ i w t * σ j w t) t w)
    rw [he]
    exact timeIntegralPrimitive_continuous _ (fun a b => (hc.comp continuous_real_toNNReal).intervalIntegrable a b)
  · exact continuous_const

/-- Amend a conull sign condition to an everywhere sign condition for
the purpose of constructing continuous stopping monitors. -/
private theorem exists_signedSafePaths (P : Measure Ω)
    (F₀ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (σ : ℕ → Ω → Path ℝ) (s : ℕ → ℝ) (hs : ∀ i, |s i| = 1)
    (hσ : ∀ i, StronglyAdapted (relativeFiltration P F₀) (fun t w => σ i w t))
    (hSign : ∀ᵐ w ∂P, ∀ i t, 0 < s i * σ i w t) :
    ∃ D : ℕ → Ω → Path ℝ,
      (∀ i, StronglyAdapted (relativeFiltration P F₀) (fun t w => D i w t)) ∧
      (∀ i t w, 0 < s i * D i w t) ∧ (∀ᵐ w ∂P, ∀ i, D i w = σ i w) := by
  classical
  let bad : Set Ω := {w | ¬∀ i t, 0 < s i * σ i w t}
  let E := (toMeasurable P bad)ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable P bad).compl
  have hE : ∀ᵐ w ∂P, w ∈ E := by
    rw [ae_iff]
    change P {w | w ∉ (toMeasurable P bad)ᶜ} = 0
    simpa only [Set.mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
      using ae_iff.mp hSign
  have hGood (w : Ω) (hw : w ∈ E) : ∀ i t, 0 < s i * σ i w t := by
    by_contra h
    exact hw (subset_toMeasurable P bad h)
  let D (i : ℕ) (w : Ω) : Path ℝ :=
    if w ∈ E then σ i w else ContinuousMap.const Time (s i)
  have hAgree : ∀ᵐ w ∂P, ∀ i, D i w = σ i w := by
    filter_upwards [hE] with w hw i
    exact ite_eq_left hw
  refine ⟨D, ?_, ?_, hAgree⟩
  · intro i
    let F := relativeFiltration P F₀
    have h := stronglyAdapted_of_measurable_modifications P F (fun t w => D i w t)
      (fun t => by
        have hm : Measurable (fun w => σ i w t) := ((hσ i t).mono (F.le t)).measurable
        have he : (fun w => D i w t) = E.piecewise (fun w => σ i w t) (fun _ => s i) := by
          funext w
          by_cases hw : w ∈ E <;> simp [D, Set.piecewise, hw]
        rw [he]
        exact hm.piecewise hEm measurable_const)
      (fun t => ⟨fun w => σ i w t, hσ i t, hAgree.mono fun w hw => congrArg (fun q : Path ℝ => q t) (hw i)⟩)
    simpa only [F, ISDE.relativeFiltration_idempotent] using h
  · intro i t w
    by_cases hw : w ∈ E
    · simpa only [D, ite_eq_left hw] using hGood w hw i t
    · change 0 < s i * (if w ∈ E then σ i w else ContinuousMap.const Time (s i)) t
      rw [ite_eq_right hw, ContinuousMap.const_apply, ← abs_mul_abs_self, hs, one_mul]
      exact zero_lt_one

private def reciprocalWindowMonitor (J D : ℕ → Ω → Path ℝ)
    (hD : ∀ i t w, D i w t ≠ 0) (k : ℕ) (w : Ω) : Path ℝ :=
  ⟨fun t => ∑ i : Fin (k+1), (‖J i.val w t‖ + ‖D i.val w t‖ + ‖(D i.val w t)⁻¹‖),
    continuous_finsetSum _ fun i _ =>
      (((J i.val w).continuous.norm).add (D i.val w).continuous.norm).add
        ((D i.val w).continuous.inv₀ (fun t => hD i.val t w)).norm⟩

omit [MeasurableSpace Ω] in
private theorem reciprocalWindowMonitor_each (J D : ℕ → Ω → Path ℝ)
    (hD : ∀ i t w, D i w t ≠ 0) {k : ℕ} (i : Fin (k+1)) (t : Time) (w : Ω) :
    let Q := ‖reciprocalWindowMonitor J D hD k w t‖
    ‖J i.val w t‖ ≤ Q ∧ ‖D i.val w t‖ ≤ Q ∧ ‖(D i.val w t)⁻¹‖ ≤ Q := by
  let g (j : Fin (k+1)) := ‖J j.val w t‖ + ‖D j.val w t‖ + ‖(D j.val w t)⁻¹‖
  have hn (j : Fin (k+1)) : 0 ≤ g j := by dsimp [g]; positivity
  have hpart : g i ≤ ∑ j, g j := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have hnorm : ‖reciprocalWindowMonitor J D hD k w t‖ = ∑ j, g j := by
    change ‖∑ j, g j‖ = ∑ j, g j
    exact Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hn j)
  dsimp only
  rw [hnorm]
  have hJ : ‖J i.val w t‖ ≤ g i :=
    (le_add_of_nonneg_right (norm_nonneg (D i.val w t))).trans
      (le_add_of_nonneg_right (norm_nonneg ((D i.val w t)⁻¹)))
  have hD' : ‖D i.val w t‖ ≤ g i :=
    (le_add_of_nonneg_left (norm_nonneg (J i.val w t))).trans
      (le_add_of_nonneg_right (norm_nonneg ((D i.val w t)⁻¹)))
  have hInv : ‖(D i.val w t)⁻¹‖ ≤ g i :=
    le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  exact ⟨hJ.trans hpart, hD'.trans hpart, hInv.trans hpart⟩

set_option maxHeartbeats 2000000 in
/-- The compensated local-martingale tests for a countable family of
continuous signed observations imply the actual joint Brownian
representation. The local windows are derived by a common level exit
for a finite prefix, and then glued by the checked inverse-integrand
uniqueness and Lévy characterization. -/
theorem exists_brownianFamily_of_signedReciprocalLocalTests
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F₀ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (J σ : ℕ → Ω → Path ℝ) (s : ℕ → ℝ) (hs : ∀ i, |s i| = 1)
    (hJ : ∀ i, StronglyAdapted (relativeFiltration P F₀) (fun t w => J i w t))
    (hJ₀ : ∀ᵐ w ∂P, ∀ i, J i w 0 = 0)
    (hσ : ∀ i, StronglyAdapted (relativeFiltration P F₀) (fun t w => σ i w t))
    (hSign : ∀ᵐ w ∂P, ∀ i t, 0 < s i * σ i w t)
    (hLocal : ∀ i, isLocalMartingale P (relativeFiltration P F₀) (fun t w => J i w t))
    (hComp : ∀ i j, isLocalMartingale P (relativeFiltration P F₀)
      (fun t w => J i w t * J j w t - reciprocalNoiseBracket σ i j t w)) :
    ∃ B : ℕ → Ω → Path ℝ, isBrownianFamily P (relativeFiltration P F₀) B ∧
      ∀ i t, TendstoInMeasure P
        (fun n => Draft.itoSum (fun r w => σ i w r) (fun r w => B i w r) t n)
        atTop (fun w => J i w t) := by
  let F := relativeFiltration P F₀
  obtain ⟨D, hDa, hPos, hAgree⟩ := exists_signedSafePaths P F₀ σ s hs hσ hSign
  have hD (i : ℕ) (t : Time) (w : Ω) : D i w t ≠ 0 :=
    right_ne_zero_of_mul (hPos i t w).ne'
  let A (m : ℕ) : Time := (m : Time) + 1
  have hA (m : ℕ) : 1 ≤ (A m : ℝ) := by
    change 1 ≤ ((m : Time) + 1 : Time).toReal
    rw [NNReal.coe_add, NNReal.coe_one]
    exact le_add_of_nonneg_left (NNReal.coe_nonneg _)
  have hApos (m : ℕ) : 0 < A m := by dsimp [A]; positivity
  let ε (m : ℕ) : Time := (A m)⁻¹
  have hε (m : ℕ) : 0 < ε m := inv_pos.mpr (hApos m)
  have hεA (m : ℕ) : (ε m : ℝ) ≤ A m := by
    change ((A m)⁻¹ : Time) ≤ A m
    exact ((inv_le_one₀ (hApos m)).mpr (by exact_mod_cast hA m)).trans (by exact_mod_cast hA m)
  let Q (k : ℕ) := reciprocalWindowMonitor J D hD k
  let τ (k m : ℕ) (w : Ω) : Time := boundedLevelExit (A m) (m : Time) (Q k w)
  have hQa (k : ℕ) : StronglyAdapted F (fun t w => Q k w t) := by
    intro t
    change StronglyMeasurable[F t]
      (fun w => ∑ i : Fin (k+1), (‖J i.val w t‖ + ‖D i.val w t‖ + ‖(D i.val w t)⁻¹‖))
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    exact (((hJ i.val t).norm).add ((hDa i.val t).norm)).add
      (((hDa i.val t).measurable.inv).stronglyMeasurable.norm)
  have hτ (k m : ℕ) : IsStoppingTime F (fun w => (τ k m w : WithTop Time)) :=
    isStoppingTime_boundedLevelExit (Q k) (fun t => (hQa k t).measurable) (A m) (m : Time)
  have hCap (k m : ℕ) (w : Ω) : τ k m w ≤ (m : Time) :=
    boundedLevelExit_le (A m) (m : Time) (Q k w)
  have hMono (k : ℕ) (w : Ω) : Monotone (fun m => τ k m w) := by
    intro m n h
    have hb : (m : Time) ≤ (n : Time) := by exact_mod_cast h
    exact boundedLevelExit_mono (Q k w)
      (NNReal.coe_le_coe.mpr (add_le_add hb (le_rfl : (1 : Time) ≤ 1))) hb
  have hEx (k : ℕ) : ∀ᵐ w ∂P, Tendsto (fun m => τ k m w) atTop atTop := by
    apply ae_of_all
    intro w
    apply tendsto_atTop.mpr
    intro t
    obtain ⟨b, hb⟩ := exists_nat_gt (prefixNorm t (Q k w))
    obtain ⟨n, hn⟩ := exists_nat_gt t
    filter_upwards [eventually_ge_atTop (max b n)] with m hm
    have ht : t < (m : Time) := hn.trans_le (by exact_mod_cast (le_max_right b n).trans hm)
    have hsmall : prefixNorm t (Q k w) < (A m : ℝ) :=
      hb.trans_le ((by exact_mod_cast (le_max_left b n).trans hm : (b : ℝ) ≤ m).trans
        (by dsimp [A]; push_cast; linarith))
    have hgap : ¬ τ k m w ≤ t := fun he =>
      (not_le_of_gt hsmall) ((boundedLevelExit_le_iff ht).mp he)
    exact (lt_of_not_ge hgap).le
  have hBound (k m : ℕ) (w : Ω) (hp : 0 < τ k m w) (i : Fin (k+1)) (t : Time)
      (ht : t ≤ τ k m w) :
      ‖J i.val w t‖ ≤ (A m : ℝ) ∧ ‖D i.val w t‖ ≤ (A m : ℝ) ∧
        ‖(D i.val w t)⁻¹‖ ≤ (A m : ℝ) := by
    have h0 : ‖Q k w 0‖ ≤ (A m : ℝ) := (boundedLevelExit_before hp).le
    have hh := boundedLevelExit_through h0 ht
    have he := reciprocalWindowMonitor_each J D hD i t w
    exact ⟨he.1.trans hh, he.2.1.trans hh, he.2.2.trans hh⟩
  have hs₂ (i : ℕ) : s i * s i = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have hmag (i : ℕ) (t : Time) (w : Ω) : s i * D i w t = ‖D i w t‖ := by
    rw [Real.norm_eq_abs, ← one_mul |D i w t|, ← hs i, ← abs_mul, abs_of_pos (hPos i t w)]
  let κ (k m : ℕ) (i : Fin (k+1)) (t : Time) (w : Ω) :=
    s i.val * max (ε m : ℝ) (min (A m : ℝ) (s i.val * D i.val w t))
  have hκa (k m : ℕ) (i : Fin (k+1)) : StronglyAdapted F (κ k m i) := by
    intro t
    have ha : Measurable[F t] (fun w => s i.val * D i.val w t) :=
      (hDa i.val t).measurable.const_mul (s i.val)
    exact ((measurable_const.max (measurable_const.min ha)).stronglyMeasurable).const_mul (s i.val)
  have hκc (k m : ℕ) (i : Fin (k+1)) (w : Ω) : Continuous (fun t => κ k m i t w) :=
    (continuous_const.max (continuous_const.min ((D i.val w).continuous.const_mul (s i.val)))).const_mul _
  have hκBound (k m : ℕ) (i : Fin (k+1)) (t : Time) (w : Ω) :
      (ε m : ℝ) ≤ s i.val * κ k m i t w ∧ ‖κ k m i t w‖ ≤ (A m : ℝ) := by
    let v := max (ε m : ℝ) (min (A m : ℝ) (s i.val * D i.val w t))
    have hlow : (ε m : ℝ) ≤ v := le_max_left _ _
    have hhigh : v ≤ (A m : ℝ) := max_le (hεA m) (min_le_left _ _)
    have hnon : 0 ≤ v := (ε m).coe_nonneg.trans hlow
    change (ε m : ℝ) ≤ s i.val * (s i.val * v) ∧ ‖s i.val * v‖ ≤ _
    rw [← mul_assoc, hs₂, one_mul, norm_mul, Real.norm_eq_abs (s i.val), hs,
      one_mul, Real.norm_of_nonneg hnon]
    exact ⟨hlow, hhigh⟩
  have hκ (k m : ℕ) (i : Fin (k+1)) (t : Time) (w : Ω)
      (hp : 0 < τ k m w) (ht : t ≤ τ k m w) : κ k m i t w = D i.val w t := by
    have hb := hBound k m w hp i t ht
    have hbig : s i.val * D i.val w t ≤ (A m : ℝ) := by rw [hmag]; exact hb.2.1
    have hsmall : (ε m : ℝ) ≤ s i.val * D i.val w t := by
      rw [hmag, NNReal.coe_inv]
      have hDpos := norm_pos_iff.mpr (hD i.val t w)
      rw [inv_le_comm₀ (NNReal.coe_pos.mpr (hApos m)) hDpos, ← norm_inv]
      exact hb.2.2
    change s i.val * max (ε m : ℝ) (min (A m : ℝ) (s i.val * D i.val w t)) = _
    rw [min_eq_right hbig, max_eq_right hsmall, ← mul_assoc, hs₂, one_mul]
  have hκOrig : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)), 0 < τ k m w →
      ∀ t ≤ τ k m w, κ k m i t w = σ i.val w t := by
    filter_upwards [hAgree] with w hw k m i hp t ht
    rw [hκ k m i t w hp ht, hw i.val]
  let M (k m : ℕ) (i : Fin (k+1)) (t : Time) (w : Ω) :=
    J i.val w (min t (τ k m w))
  have hJBound (k m : ℕ) (i : Fin (k+1)) :
      ∀ᵐ w ∂P, ∀ t ≤ τ k m w, ‖J i.val w t‖ ≤ (A m : ℝ) := by
    filter_upwards [hJ₀] with w h0 t ht
    rcases eq_zero_or_pos (τ k m w) with he | hp
    · have het : t = 0 := le_antisymm (he ▸ ht) bot_le
      rw [het, h0 i.val, norm_zero]
      exact (A m).coe_nonneg
    · exact (hBound k m w hp i t ht).1
  have hM (k m : ℕ) (i : Fin (k+1)) : Martingale (M k m i) F P := by
    have h := martingale_stoppedLocal_of_ae_uniformBound (hJ i.val) (fun w => (J i.val w).continuous)
      (hLocal i.val) (hτ k m) (A m) ((hJBound k m i).mono fun w hw t ht => hw t (WithTop.coe_le_coe.mp ht))
    convert h using 1
    funext t w
    change _ = stoppedProcess (fun r p => J i.val p r) (fun p => (τ k m p : WithTop Time)) t w
    rw [ISDE.stoppedProcess_coeTime_apply]
  have hM₂ (k m : ℕ) (i : Fin (k+1)) (t : Time) : MemLp (M k m i t) 2 P :=
    MemLp.of_bound (((hM k m i).stronglyAdapted t).mono (F.le t)).aestronglyMeasurable (A m)
      ((hJBound k m i).mono fun w hw => hw _ (min_le_right _ _))
  have hM₀ (k m : ℕ) (i : Fin (k+1)) : M k m i 0 =ᵐ[P] 0 := by
    filter_upwards [hJ₀] with w hw
    change J i.val w (min 0 (τ k m w)) = 0
    rw [min_eq_left (show (0 : Time) ≤ τ k m w from bot_le), hw i.val]
  have hDwindows (k m : ℕ) : Nonempty (ISDE.StoppedReciprocalDriverPaths P F
      (M k m) (κ k m) (τ k m)) := by
    apply exists_signedStoppedReciprocalDriverPaths P F₀ (M k m) (κ k m) (fun i => s i.val)
      (fun i => hs i.val) (τ k m) (hτ k m) (A m) (ε m) (m : Time) (hε m)
        (hCap k m) (hM k m) (hM₂ k m) (hM₀ k m)
    · intro i
      exact ae_of_all _ fun w t => by simp only [M, min_assoc, min_self]
    · intro i
      exact ae_of_all _ fun w => (J i.val w).continuous.comp (continuous_id.min continuous_const)
    · exact hκa k m
    · exact fun i => ae_of_all _ (hκc k m i)
    · exact fun i => ae_of_all _ fun w t => hκBound k m i t w
    · intro i j
      let V (t : Time) (w : Ω) := J i.val w t * J j.val w t - reciprocalNoiseBracket σ i.val j.val t w
      have hVa : StronglyAdapted F V :=
        ((hJ i.val).mul (hJ j.val)).sub (reciprocalNoiseBracket_a F σ hσ i.val j.val)
      have hVc (w : Ω) : Continuous (fun t => V t w) :=
        ((J i.val w).continuous.mul (J j.val w).continuous).sub
          (reciprocalNoiseBracket_c σ i.val j.val w)
      have hVbound : ∀ᵐ w ∂P, ∀ (t : Time), (t : WithTop Time) ≤ (τ k m w : WithTop Time) →
          ‖V t w‖ ≤ (A m : ℝ)^2 + (A m : ℝ)^2 * (m : ℝ) := by
        filter_upwards [hAgree, hJBound k m i, hJBound k m j] with w hAgr hBi hBj t ht
        have ht' := WithTop.coe_le_coe.mp ht
        have hProd : ‖J i.val w t * J j.val w t‖ ≤ (A m : ℝ)^2 := by
          rw [norm_mul, pow_two]
          exact mul_le_mul (hBi t ht') (hBj t ht') (norm_nonneg _) (A m).coe_nonneg
        have hBracket : ‖reciprocalNoiseBracket σ i.val j.val t w‖ ≤ (A m : ℝ)^2 * (m : ℝ) := by
          rcases eq_zero_or_pos (τ k m w) with hzero | hpos
          · have htz : t = 0 := le_antisymm (hzero ▸ ht') bot_le
            have hzero' : reciprocalNoiseBracket σ i.val j.val 0 w = 0 := by
              by_cases he : i.val = j.val <;> simp [reciprocalNoiseBracket, he, timeIntegral]
            rw [htz, hzero', norm_zero]
            positivity
          · by_cases he : i.val = j.val
            · rw [reciprocalNoiseBracket, ite_eq_left he, timeIntegral]
              have hI := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := (0 : ℝ)) (b := (t : ℝ)) (C := (A m : ℝ)^2)
                (f := fun r => σ i.val w r.toNNReal * σ j.val w r.toNNReal) (by
                  intro r hr
                  rw [uIoc_of_le t.coe_nonneg] at hr
                  have hrt := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht'
                  rw [← hAgr i.val, ← hAgr j.val, norm_mul, pow_two]
                  exact mul_le_mul (hBound k m w hpos i _ hrt).2.1
                    (hBound k m w hpos j _ hrt).2.1 (norm_nonneg _) (A m).coe_nonneg)
              rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hI
              have htReal : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast ht'.trans (hCap k m w)
              exact hI.trans (mul_le_mul_of_nonneg_left htReal (sq_nonneg _))
            · rw [reciprocalNoiseBracket, ite_eq_right he, norm_zero]
              positivity
        exact (norm_sub_le _ _).trans (add_le_add hProd hBracket)
      have hStop := martingale_stoppedLocal_of_ae_uniformBound hVa hVc (hComp i.val j.val)
        (hτ k m) _ hVbound
      have hAdapted : StronglyAdapted F (fun t w =>
          ISDE.stoppedDiagonalCovariance (κ k m) (τ k m) i j t w) := by
        let κPath (l : Fin (k+1)) (w : Ω) : Path ℝ := ⟨fun t => κ k m l t w, hκc k m l w⟩
        have ha := (reciprocalNoiseBracket_a F κPath (hκa k m) i j).stoppedProcess
          (reciprocalNoiseBracket_c κPath i j) (hτ k m)
        have he : stoppedProcess (reciprocalNoiseBracket κPath i j) (fun w => (τ k m w : WithTop Time)) =
            fun t w => ISDE.stoppedDiagonalCovariance (κ k m) (τ k m) i j t w := by
          funext t w
          rw [ISDE.stoppedProcess_coeTime_apply]
          rfl
        exact he ▸ ha
      apply hStop.congr ((((hM k m i).stronglyAdapted).mul (hM k m j).stronglyAdapted).sub hAdapted)
      intro t
      filter_upwards [hκOrig] with w hw
      rw [ISDE.stoppedProcess_coeTime_apply]
      change V (min t (τ k m w)) w = M k m i t w * M k m j t w -
        ISDE.stoppedDiagonalCovariance (κ k m) (τ k m) i j t w
      unfold V M reciprocalNoiseBracket ISDE.stoppedDiagonalCovariance
      have he : i.val = j.val ↔ i = j := ⟨fun he => Fin.ext he, congrArg Fin.val⟩
      by_cases hij : i = j
      · have hev := he.mpr hij
        rcases eq_zero_or_pos (τ k m w) with hzero | hpos
        · simp [hij, hzero, timeIntegral]
        · simp only [ite_eq_left hij, ite_eq_left hev, timeIntegral]
          congr 1
          apply intervalIntegral.integral_congr
          intro r hr
          rw [uIcc_of_le (min t (τ k m w)).coe_nonneg] at hr
          have hrle := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right t (τ k m w))
          change (σ i.val w r.toNNReal) * (σ j.val w r.toNNReal) =
            κ k m i r.toNNReal w * κ k m j r.toNNReal w
          rw [hw k m i hpos _ hrle, hw k m j hpos _ hrle]
      · simp only [ite_eq_right hij, ite_eq_right (fun h => hij (he.mp h))]
  let L (k m : ℕ) := Classical.choice (hDwindows k m)
  exact exists_brownianFamily_of_stoppedReciprocalWindows P F₀ J (fun i r w => σ i w r)
    τ hτ hMono hEx κ hκOrig L

end GLNSpde
