module

public import GLNSpde.Finite.ZeroTailExtensionBrownian
public import GLNSpde.Finite.StrictGLSDE

/-! Insert an absorbing zero tail into an actual finite GL particle law.
The extra independent Brownian drivers are constructed on a product basis. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic
open scoped BigOperators NNReal ENNReal

namespace GLNSpde

open Draft

/-- Insert a terminal zero block into a decreasing nonnegative row. -/
def glZeroExtendRow {r n : ℕ} (_h : r ≤ n) (x : WPlus r) : WPlus n := by
  let z : Fin n → ℝ := fun i => if hi : i.val < r then x.val ⟨i.val, hi⟩ else 0
  refine ⟨z, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j.val < r
    · have hi : i.val < r := lt_of_le_of_lt hij hj
      simpa only [z, dite_eq_left hi, dite_eq_left hj] using
        x.property.1 (show (⟨i.val, hi⟩ : Fin r) ≤ ⟨j.val, hj⟩ from hij)
    · by_cases hi : i.val < r
      · simpa only [z, dite_eq_left hi, dite_eq_right hj] using x.property.2 ⟨i.val, hi⟩
      · simp only [z, dite_eq_right hi, dite_eq_right hj, le_refl]
  · intro i
    by_cases hi : i.val < r
    · simpa only [z, dite_eq_left hi] using x.property.2 ⟨i.val, hi⟩
    · simp only [z, dite_eq_right hi, le_refl]

theorem continuous_glZeroExtendRow {r n : ℕ} (h : r ≤ n) : Continuous (glZeroExtendRow h) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun x : WPlus r => if hi : i.val < r then x.val ⟨i.val, hi⟩ else 0)
  by_cases hi : i.val < r
  · rw [show (fun x : WPlus r => if hi : i.val < r then x.val ⟨i.val, hi⟩ else 0) =
        (fun x => x.val ⟨i.val, hi⟩) from funext fun _ => dite_eq_left hi]
    exact (continuous_apply (⟨i.val, hi⟩ : Fin r)).comp continuous_subtype_val
  · simpa only [dite_eq_right hi] using (continuous_const : Continuous (fun _ : WPlus r => (0 : ℝ)))

@[simp] theorem glZeroExtendRow_prefix {r n : ℕ} (h : r ≤ n) (x : WPlus r) (i : Fin r) :
    (glZeroExtendRow h x).val (Fin.castLE h i) = x.val i := by
  simp [glZeroExtendRow, i.isLt]

@[simp] theorem glZeroExtendRow_tail {r n : ℕ} (h : r ≤ n) (x : WPlus r)
    (i : Fin n) (hi : r ≤ i.val) : (glZeroExtendRow h x).val i = 0 := by
  simp [glZeroExtendRow, Nat.not_lt.mpr hi]

@[simp] theorem glPrefixRow_zeroExtend {r n : ℕ} (h : r ≤ n) (x : WPlus r) :
    glPrefixRow h (glZeroExtendRow h x) = x := by
  apply Subtype.ext
  funext i
  exact glZeroExtendRow_prefix h x i

/-- The inserted zero tail has zero diffusion and zero drift. On its
prefix the drift is exactly the original lower-rank drift. -/
theorem glFiniteDrift_zeroExtend (θ : ℝ) {r n : ℕ} (h : r ≤ n) (x : WPlus r) (i : Fin n) :
    glFiniteDrift θ (glZeroExtendRow h x).val i =
      if hi : i.val < r then glFiniteDrift θ x.val ⟨i.val, hi⟩ else 0 := by
  by_cases hi : i.val < r
  · rw [dite_eq_left hi]
    have hprefix := glFiniteDrift_prefix_zeroTail θ h (glZeroExtendRow h x).val
      (glZeroExtendRow_tail h x) (⟨i.val, hi⟩ : Fin r)
    have he : (fun j => (glZeroExtendRow h x).val (Fin.castLE h j)) = x.val := by
      funext j
      exact glZeroExtendRow_prefix h x j
    rw [he] at hprefix
    exact hprefix.symm
  · rw [dite_eq_right hi]
    have hz := glZeroExtendRow_tail h x i (Nat.le_of_not_gt hi)
    simp [glFiniteDrift, finiteInteraction, hz]

def glZeroExtendPath {r n : ℕ} (h : r ≤ n) (p : Path (WPlus r)) : Path (WPlus n) :=
  (⟨glZeroExtendRow h, continuous_glZeroExtendRow h⟩ : C(WPlus r, WPlus n)).comp p

theorem continuous_glZeroExtendPath {r n : ℕ} (h : r ≤ n) : Continuous (glZeroExtendPath h) :=
  ContinuousMap.continuous_postcomp _

def glZeroExtendLaw {r n : ℕ} (h : r ≤ n) (μ : PathLaw (WPlus r)) : PathLaw (WPlus n) :=
  μ.map (glZeroExtendPath h)

theorem glZeroExtendLaw_start {r n : ℕ} (h : r ≤ n) (μ : PathLaw (WPlus r))
    (x : WPlus r) (hstart : startsAt μ x) : startsAt (glZeroExtendLaw h μ) (glZeroExtendRow h x) := by
  change ∀ᵐ p ∂(glZeroExtendLaw h μ : Measure (Path (WPlus n))), p 0 = glZeroExtendRow h x
  rw [glZeroExtendLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_glZeroExtendPath h).measurable.aemeasurable
    ((measurableSet_singleton _).preimage (ContinuousMap.measurable_eval 0))).mpr
  filter_upwards [hstart] with p hp
  change glZeroExtendRow h (p 0) = glZeroExtendRow h x
  rw [hp]

private def zeroExtensionDriverIndex (r n : ℕ) (i : Fin n) : Fin r ⊕ Fin n :=
  if hi : i.val < r then Sum.inl ⟨i.val, hi⟩ else Sum.inr i

private theorem zeroExtensionDriverIndex_injective (r n : ℕ) :
    Function.Injective (zeroExtensionDriverIndex r n) := by
  intro i j he
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp only [zeroExtensionDriverIndex, dite_eq_left hi, dite_eq_left hj, Sum.inl.injEq] at he
    exact Fin.ext (congrArg (fun u : Fin r => u.val) he)
  · simp only [zeroExtensionDriverIndex, dite_eq_left hi, dite_eq_right hj] at he
    cases he
  · simp only [zeroExtensionDriverIndex, dite_eq_right hi, dite_eq_left hj] at he
    cases he
  · simpa only [zeroExtensionDriverIndex, dite_eq_right hi, dite_eq_right hj, Sum.inr.injEq] using he

/-- Any supplied weak rank-r GL law extends to rank-n by inserting zeros.
The additional Brownian coordinates come from an independent constructed
basis, and the original prefix drivers are retained. -/
theorem glZeroExtendLaw_solvesSDE (θ : ℝ) {r n : ℕ} (h : r ≤ n) (μ : PathLaw (WPlus r))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i)) :
    solvesSDE (glZeroExtendLaw h μ) (fun x i => x.1 i) (fun x i => x.1 i)
      (fun x i => glFiniteDrift θ x.1 i) := by
  obtain ⟨Ω, mΩ, P, F, Y, B, hY, hYlaw, hYa, hcoord, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := mΩ
  let Ξ := ConstructedLogBrownianSpace n
  let Q : Measure Ξ := constructedLogBrownianMeasure n
  let G := constructedLogBrownianFiltration n
  let R : ProbabilityMeasure (Ω × Ξ) := ⟨(P : Measure Ω).prod Q, inferInstance⟩
  let H := glProductFiltration F G
  let Z : Ω × Ξ → Path (WPlus n) := fun ω => glZeroExtendPath h (Y ω.1)
  let C : Fin n → Ω × Ξ → Path ℝ :=
    fun i => Sum.elim (fun j ω => B j ω.1) (fun j ω => LogBrownianDrivers n j ω.2)
      (zeroExtensionDriverIndex r n i)
  have hCB : isBrownianFamily (R : Measure (Ω × Ξ)) H C :=
    isBrownianFamily_precomp (isBrownianFamily_sum_on_product hB (logBrownianFamily n))
      (zeroExtensionDriverIndex r n) (zeroExtensionDriverIndex_injective r n)
  have hZm : Measurable Z := (continuous_glZeroExtendPath h).measurable.comp (hY.comp measurable_fst)
  have hp : MeasurePreserving (Prod.fst : Ω × Ξ → Ω) (R : Measure (Ω × Ξ)) P := measurePreserving_fst
  refine ⟨Ω × Ξ, inferInstance, R, H, Z, C, hZm, ?_, ?_, ?_, hCB, ?_, ?_⟩
  · rw [glZeroExtendLaw, ProbabilityMeasure.toMeasure_map]
    rw [show Z = glZeroExtendPath h ∘ Y ∘ Prod.fst from rfl,
      ← Measure.map_map (continuous_glZeroExtendPath h).measurable (hY.comp measurable_fst),
      ← Measure.map_map hY measurable_fst, hp.map_eq, hYlaw]
  · intro t
    have hYt : Measurable[F t] (fun ω => Y ω t) := by
      rw [BorelSpace.measurable_eq (α := WPlus r)]
      exact hYa t
    have hZt := (continuous_glZeroExtendRow h).measurable.comp
      (hYt.comp (@measurable_fst Ω Ξ (F t) (G t)))
    rw [BorelSpace.measurable_eq (α := WPlus n)] at hZt
    exact hZt
  · intro i t
    change Measurable[(F t).prod (G t)] (fun ω : Ω × Ξ =>
      if hi : i.val < r then (Y ω.1 t).val ⟨i.val, hi⟩ else 0)
    by_cases hi : i.val < r
    · simpa only [dite_eq_left hi, Function.comp_def] using
        (hcoord (⟨i.val, hi⟩ : Fin r) t).comp (@measurable_fst Ω Ξ (F t) (G t))
    · simpa only [dite_eq_right hi] using
        (measurable_const : Measurable[(F t).prod (G t)] (fun _ : Ω × Ξ => (0 : ℝ)))
  · filter_upwards [hp.quasiMeasurePreserving.ae hint] with ω hω i t
    by_cases hi : i.val < r
    · have he : (fun u : ℝ => glFiniteDrift θ (Z ω u.toNNReal).val i) =
          fun u => glFiniteDrift θ (Y ω.1 u.toNNReal).val ⟨i.val, hi⟩ := by
        funext u
        exact (glFiniteDrift_zeroExtend θ h _ i).trans (dite_eq_left hi)
      rw [he]
      exact hω ⟨i.val, hi⟩ t
    · have he : (fun u : ℝ => glFiniteDrift θ (Z ω u.toNNReal).val i) = fun _ => 0 := by
        funext u
        exact (glFiniteDrift_zeroExtend θ h _ i).trans (dite_eq_right hi)
      rw [he]
      exact intervalIntegrable_const
  · intro i T
    change TendstoInMeasure ((P : Measure Ω).prod Q) _ _ _
    by_cases hi : i.val < r
    · have hconv := tendstoInMeasure_fst_product (Q := Q) (hSDE (⟨i.val, hi⟩ : Fin r) T)
      have hCeq : (fun t ω => C i ω t) = (fun t ω => B (⟨i.val, hi⟩ : Fin r) ω.1 t) := by
        funext t ω
        simp only [C, zeroExtensionDriverIndex, dite_eq_left hi, Sum.elim_inl]
      have hXeq : (fun t ω => (Z ω t).val i) = (fun t ω => (Y ω.1 t).val ⟨i.val, hi⟩) := by
        funext t ω
        exact dite_eq_left hi
      have hbeq : (fun t ω => glFiniteDrift θ (Z ω t).val i) =
          (fun t ω => glFiniteDrift θ (Y ω.1 t).val ⟨i.val, hi⟩) := by
        funext t ω
        exact (glFiniteDrift_zeroExtend θ h _ i).trans (dite_eq_left hi)
      have hleft (m : ℕ) : itoSum (fun t ω => (Z ω t).val i) (fun t ω => C i ω t) T m =
          (fun ω : Ω × Ξ => itoSum (fun t ω => (Y ω t).val ⟨i.val, hi⟩)
            (fun t ω => B ⟨i.val, hi⟩ ω t) T m ω.1) := by
        rw [hXeq, hCeq]
        rfl
      have hright : (fun ω : Ω × Ξ => (Z ω T).val i - (Z ω 0).val i -
          timeIntegral (fun u => glFiniteDrift θ (Z ω u).val i) T) =
          (fun ω : Ω × Ξ => (Y ω.1 T).val ⟨i.val, hi⟩ - (Y ω.1 0).val ⟨i.val, hi⟩ -
            timeIntegral (fun u => glFiniteDrift θ (Y ω.1 u).val ⟨i.val, hi⟩) T) := by
        funext ω
        rw [show (Z ω T).val i = (Y ω.1 T).val ⟨i.val, hi⟩ from congrFun (congrFun hXeq T) ω,
          show (Z ω 0).val i = (Y ω.1 0).val ⟨i.val, hi⟩ from congrFun (congrFun hXeq 0) ω]
        congr 1
        exact congrArg (fun f => timeIntegral f T) (funext fun u => congrFun (congrFun hbeq u) ω)
      simp_rw [hleft, hright]
      exact hconv
    · have hXeq : (fun t ω => (Z ω t).val i) = fun _ _ => 0 := by
        funext t ω
        exact dite_eq_right hi
      have hbeq : (fun t ω => glFiniteDrift θ (Z ω t).val i) = fun _ _ => 0 := by
        funext t ω
        exact (glFiniteDrift_zeroExtend θ h _ i).trans (dite_eq_right hi)
      rw [hXeq]
      have hzeroAt (t : Time) (ω : Ω × Ξ) : (Z ω t).val i = 0 :=
        congrFun (congrFun hXeq t) ω
      change TendstoInMeasure ((P : Measure Ω).prod Q)
        (fun m => itoSum (fun (_ : Time) (_ : Ω × Ξ) => (0 : ℝ)) (fun t ω => C i ω t) T m)
        atTop (fun ω => (Z ω T).val i - (Z ω 0).val i -
          timeIntegral (fun u => glFiniteDrift θ (Z ω u).val i) T)
      simp only [hzeroAt]
      have hleft (m : ℕ) : itoSum (fun (_ : Time) (_ : Ω × Ξ) => (0 : ℝ)) (fun t ω => C i ω t) T m = fun _ => 0 := by
        funext ω
        simp only [itoSum, zero_mul, Finset.sum_const_zero]
      have hright : (fun ω : Ω × Ξ => 0 - 0 - timeIntegral (fun u => glFiniteDrift θ (Z ω u).val i) T) = fun _ => 0 := by
        funext ω
        rw [show (fun u => glFiniteDrift θ (Z ω u).val i) = (fun _ => 0) from
          funext fun u => congrFun (congrFun hbeq u) ω]
        simp only [timeIntegral, intervalIntegral.integral_zero, sub_self]
      apply TendstoInMeasure.congr
        (fun m => ae_of_all _ fun ω => (congrFun (hleft m) ω).symm)
        (ae_of_all _ fun ω => (congrFun hright ω).symm)
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all _ fun _ => tendsto_const_nhds)

/-- The unconditional law whose first `r` particles start strictly
positive and simple and whose remaining coordinates are identically zero. -/
def zeroTailStrictGLFiniteLaw (θ : ℝ) {r n : ℕ} (h : r ≤ n) (x : StrictWPlus r) :
    PathLaw (WPlus n) := glZeroExtendLaw h (strictGLFiniteLaw θ x)

theorem zeroTailStrictGLFiniteLaw_start (θ : ℝ) {r n : ℕ} (h : r ≤ n) (x : StrictWPlus r) :
    startsAt (zeroTailStrictGLFiniteLaw θ h x) (glZeroExtendRow h x.val) :=
  glZeroExtendLaw_start h _ x.val (strictGLFiniteLaw_start θ x)

theorem zeroTailStrictGLFiniteLaw_solvesSDE (θ : ℝ) {r n : ℕ} (h : r ≤ n) (x : StrictWPlus r) :
    solvesSDE (zeroTailStrictGLFiniteLaw θ h x)
      (fun y i => y.val i) (fun y i => y.val i) (fun y i => glFiniteDrift θ y.val i) :=
  glZeroExtendLaw_solvesSDE θ h _ (strictGLFiniteLaw_solvesSDE θ x)

/-- Proposition 2.17 for the constructed finite law with an absorbing
zero tail. Its polynomial retains the requested ambient rank scaling. -/
theorem zeroTailStrictGLFinitePolynomialLaw_solvesSPDE (θ : ℝ) {r n : ℕ}
    (h : r ≤ n) (x : StrictWPlus r) :
    solvesSPDE Subtype.val (finiteGLPolynomialLaw (zeroTailStrictGLFiniteLaw θ h x))
      (glDrift θ) 1 :=
  finiteGLPolynomialLaw_solvesSPDE θ _ (zeroTailStrictGLFiniteLaw_solvesSDE θ h x)

/-- A closed row with a simple positive prefix and an arbitrary zero tail
has an actual finite weak GL law. Empty positive prefixes are included. -/
theorem exists_finiteGL_law_of_simple_positive_prefix (θ : ℝ) {r n : ℕ} (h : r ≤ n)
    (y : WPlus n)
    (hstrict : StrictAnti (fun i : Fin r => y.val (Fin.castLE h i)))
    (hpositive : ∀ i : Fin r, 0 < y.val (Fin.castLE h i))
    (hzero : ∀ j : Fin n, r ≤ j.val → y.val j = 0) :
    ∃ μ : PathLaw (WPlus n), startsAt μ y ∧
      solvesSDE μ (fun x i => x.val i) (fun x i => x.val i) (fun x i => glFiniteDrift θ x.val i) := by
  let x : StrictWPlus r := ⟨glPrefixRow h y, hstrict, hpositive⟩
  refine ⟨zeroTailStrictGLFiniteLaw θ h x, ?_, zeroTailStrictGLFiniteLaw_solvesSDE θ h x⟩
  have he : glZeroExtendRow h x.val = y := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val < r
    · change (if hi : i.val < r then (glPrefixRow h y).val ⟨i.val, hi⟩ else 0) = y.val i
      rw [dite_eq_left hi]
      rfl
    · rw [glZeroExtendRow_tail h _ i (Nat.le_of_not_gt hi), hzero i (Nat.le_of_not_gt hi)]
  rw [← he]
  exact zeroTailStrictGLFiniteLaw_start θ h x

end GLNSpde
