module

public import GLNSpde.Finite.ZeroTailAbsorption

/-! Exact removal of a zero terminal block from the finite particle drift. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace GLNSpde

open Draft

/-- Keep the first `r` coordinates of a decreasing nonnegative row. -/
def glPrefixRow {r n : ℕ} (h : r ≤ n) (x : WPlus n) : WPlus r :=
  ⟨fun i => x.val (Fin.castLE h i),
    ⟨fun _ _ hij => x.property.1 (by simpa only [Fin.le_def, Fin.val_castLE] using hij),
      fun i => x.property.2 (Fin.castLE h i)⟩⟩

theorem continuous_glPrefixRow {r n : ℕ} (h : r ≤ n) : Continuous (glPrefixRow h) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (Fin.castLE h i)).comp continuous_subtype_val

/-- Keeping the positive-rank block of a zero-tailed row preserves the
finite GL drift exactly. There is no shift of the parameter. -/
theorem glFiniteDrift_prefix_zeroTail (θ : ℝ) {r n : ℕ} (h : r ≤ n) (x : Fin n → ℝ)
    (hx : ∀ j, r ≤ j.val → x j = 0) (i : Fin r) :
    glFiniteDrift θ (fun j => x (Fin.castLE h j)) i = glFiniteDrift θ x (Fin.castLE h i) := by
  let a : Fin n → ℝ := fun j => x (Fin.castLE h i) * x j / (x (Fin.castLE h i) - x j)
  have hfull {m : ℕ} (y : Fin m → ℝ) (j : Fin m) :
      (∑ k ∈ Finset.univ.erase j, y j * y k / (y j - y k)) =
        ∑ k, y j * y k / (y j - y k) := by
    have he := Finset.sum_erase_add Finset.univ
      (fun k => y j * y k / (y j - y k)) (Finset.mem_univ j)
    simpa only [sub_self, div_zero, add_zero] using he
  unfold glFiniteDrift finiteInteraction
  simp only [add_zero]
  rw [hfull (fun j : Fin r => x (Fin.castLE h j)) i, hfull x (Fin.castLE h i)]
  congr 1
  change (∑ j : Fin r, a (Fin.castLE h j)) = ∑ j : Fin n, a j
  symm
  apply Finset.sum_bij_ne_zero
    (fun j _ (hj : a j ≠ 0) => (⟨j.val, by
      by_contra! hbad
      have hz := hx j hbad
      exact hj (by simp [a, hz])⟩ : Fin r))
  · intro j _ _
    exact Finset.mem_univ _
  · intro j _ hj k _ hk he
    have hv := congrArg (fun u : Fin r => u.val) he
    exact Fin.ext hv
  · intro j _ hj
    refine ⟨Fin.castLE h j, Finset.mem_univ _, hj, ?_⟩
    apply Fin.ext
    rfl
  · intro j _ hj
    congr 1

/-- Restricting an independent Brownian family to an injectively indexed
subfamily keeps the same filtration and full-future independence. -/
theorem isBrownianFamily_precomp {I J Ω : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration Time m} {B : I → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) (f : J → I) (hf : Function.Injective f) :
    isBrownianFamily P F (fun j => B (f j)) := by
  refine ⟨fun j => hB.1 (f j), hB.2.1.precomp hf, fun j => hB.2.2.1 (f j),
    fun j t => hB.2.2.2.1 (f j) t, ?_⟩
  intro s
  apply indep_of_indep_of_le_left (hB.2.2.2.2 s)
  apply iSup_le
  intro j
  apply iSup_le
  intro u
  apply le_iSup_of_le (f j)
  exact le_iSup (fun v : Time => MeasurableSpace.comap
    (fun ω => B (f j) ω (s + v) - B (f j) ω s) (borel ℝ)) u

/-- Coordinate projection of a finite nonnegative particle path. -/
def glPrefixPath {r n : ℕ} (h : r ≤ n) (p : Path (WPlus n)) : Path (WPlus r) :=
  (⟨glPrefixRow h, continuous_glPrefixRow h⟩ : C(WPlus n, WPlus r)).comp p

theorem continuous_glPrefixPath {r n : ℕ} (h : r ≤ n) : Continuous (glPrefixPath h) :=
  ContinuousMap.continuous_postcomp _

/-- The law of its retained-rank path. -/
noncomputable def glPrefixLaw {r n : ℕ} (h : r ≤ n) (μ : PathLaw (WPlus n)) : PathLaw (WPlus r) :=
  μ.map (glPrefixPath h)

theorem glPrefixLaw_startsAt {r n : ℕ} (h : r ≤ n) (μ : PathLaw (WPlus n))
    (x : WPlus n) (hx : startsAt μ x) : startsAt (glPrefixLaw h μ) (glPrefixRow h x) := by
  change ∀ᵐ p ∂(glPrefixLaw h μ : Measure (Path (WPlus r))), p 0 = glPrefixRow h x
  rw [glPrefixLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_glPrefixPath h).measurable.aemeasurable
    ((measurableSet_singleton (glPrefixRow h x)).preimage (ContinuousMap.measurable_eval 0))).mpr
  filter_upwards [hx] with p hp
  change glPrefixRow h (p 0) = glPrefixRow h x
  rw [hp]

/-- Removing an initially zero terminal block of a weak finite GL law
gives the same weak SDE at the smaller rank, with the same parameter. -/
theorem finiteGL_prefixLaw_solvesSDE (θ : ℝ) {r n : ℕ} (h : r ≤ n)
    (μ : PathLaw (WPlus n)) (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (hxzero : ∀ j, r ≤ j.val → x.val j = 0) :
    solvesSDE (glPrefixLaw h μ) (fun x i => x.1 i) (fun x i => x.1 i)
      (fun x i => glFiniteDrift θ x.1 i) := by
  have htail := finiteGL_zero_tail_absorbing θ μ x hstart hSDE r hxzero
  obtain ⟨Ω, mΩ, P, F, Y, B, hY, hYlaw, hYa, hcoord, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := mΩ
  let Z : Ω → Path (WPlus r) := fun ω => glPrefixPath h (Y ω)
  have hZm : Measurable Z := (continuous_glPrefixPath h).measurable.comp hY
  have htailΩ : ∀ᵐ ω ∂(P : Measure Ω), ∀ t j, r ≤ j.val → (Y ω t).val j = 0 := by
    rw [← hYlaw] at htail
    exact ae_of_ae_map hY.aemeasurable htail
  refine ⟨Ω, mΩ, P, F, Z, (fun i => B (Fin.castLE h i)), hZm, ?_, ?_, ?_,
    isBrownianFamily_precomp hB (Fin.castLE h) (Fin.castLE_injective h), ?_, ?_⟩
  · rw [glPrefixLaw, ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map (continuous_glPrefixPath h).measurable hY).symm.trans
      (congrArg (Measure.map (glPrefixPath h)) hYlaw)
  · intro t
    have hYt : Measurable[F t] (fun ω => Y ω t) := by
      rw [BorelSpace.measurable_eq (α := WPlus n)]
      exact hYa t
    have hZt : Measurable[F t] (fun ω => Z ω t) :=
      (continuous_glPrefixRow h).measurable.comp hYt
    rwa [BorelSpace.measurable_eq (α := WPlus r)] at hZt
  · intro i t
    exact hcoord (Fin.castLE h i) t
  · filter_upwards [hint, htailΩ] with ω hi ht i t
    have he : (fun u : ℝ => glFiniteDrift θ (Z ω u.toNNReal).val i) =
        (fun u : ℝ => glFiniteDrift θ (Y ω u.toNNReal).val (Fin.castLE h i)) := by
      funext u
      exact glFiniteDrift_prefix_zeroTail θ h (Y ω u.toNNReal).val (ht u.toNNReal) i
    rw [he]
    exact hi (Fin.castLE h i) t
  · intro i T
    have he : (fun ω => (Y ω T).val (Fin.castLE h i) - (Y ω 0).val (Fin.castLE h i) -
        timeIntegral (fun u => glFiniteDrift θ (Y ω u).val (Fin.castLE h i)) T) =ᵐ[(P : Measure Ω)]
        (fun ω => (Z ω T).val i - (Z ω 0).val i -
          timeIntegral (fun u => glFiniteDrift θ (Z ω u).val i) T) := by
      filter_upwards [htailΩ] with ω ht
      congr 1
      unfold timeIntegral
      apply intervalIntegral.integral_congr
      intro u _
      exact (glFiniteDrift_prefix_zeroTail θ h (Y ω u.toNNReal).val (ht u.toNNReal) i).symm
    exact (hSDE (Fin.castLE h i) T).congr_right he

end GLNSpde
