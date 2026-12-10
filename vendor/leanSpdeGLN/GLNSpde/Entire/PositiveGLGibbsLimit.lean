import GLNSpde.Entire.PositiveGLGibbsKernel
import GLNSpde.Stochastic.WeakContinuousMapping
import Mathlib.Topology.Sequences
import ISDE.Probability.PolishPath

/-! Weak passage of the Gibbs tests in Proposition 2.16. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology

namespace GLNSpde
open Draft

theorem continuousAt_glGibbsWall_of_pos {p : Path UpsilonPlus} {i : ℕ} {a b : Time}
    (hp : ∀ t : Window a b, 0 < (p t.val).val.1 i) :
    ContinuousAt (fun p => glGibbsWall p i a b) p := by
  have hP : p ∈ positiveLogWindowDomain i 1 a b := fun j t => by
    have hj : j.val = 0 := by omega
    simpa only [hj, add_zero] using hp t
  exact (continuous_apply (0 : Fin 1)).continuousAt.comp
    ((continuousOn_positiveLogWindow i 1 a b).continuousAt
      ((isOpen_positiveLogWindowDomain i 1 a b).mem_nhds hP))

private theorem continuousAt_glGibbsEndpoint {p : Path UpsilonPlus} {i : ℕ} {t : Time}
    (hp : 0 < (p t).val.1 i) : ContinuousAt (fun p => logCoordinate p i t) p :=
  ((glPositiveCoordinate i).continuous.comp (continuous_eval_const t)).continuousAt.log hp.ne'

/-- The conditional bridge integral varies continuously at every path
with strictly ordered positive coordinates. -/
theorem continuousAt_glGibbsConditionalIntegral (l k : ℕ) {a b : Time}
    (hab : a < b) {p : Path UpsilonPlus}
    (hp : ∀ t : Time, strictPositive (p t).val.1)
    {f : BridgePaths a b k → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ q, ‖f q‖ ≤ C) :
    ContinuousAt (fun p => ∫ q, f q ∂glGibbsConditionalKernel l k a b p) p := by
  let : PolishSpace (Path UpsilonPlus) := ISDE.polishSpace_path _
  change Tendsto _ (𝓝 p) _
  rw [tendsto_nhds_iff_seq_tendsto]
  intro pN hPN
  let X (z : Path UpsilonPlus) i := logCoordinate z (l + (i : Fin k).val) a
  let Y (z : Path UpsilonPlus) i := logCoordinate z (l + (i : Fin k).val) b
  let L (z : Path UpsilonPlus) := glGibbsWall z (l+k) a b
  let U (z : Path UpsilonPlus) := if l = 0 then none else some (glGibbsWall z (l-1) a b)
  have hlog (t : Time) (i j : ℕ) (hij : i < j) :
      logCoordinate p j t < logCoordinate p i t :=
    Real.strictMonoOn_log ((hp t).2 j) ((hp t).2 i) ((hp t).1 hij)
  have hx : Tendsto (fun n => X (pN n)) atTop (𝓝 (X p)) := tendsto_pi_nhds.mpr fun i =>
    (continuousAt_glGibbsEndpoint ((hp a).2 (l+i.val))).tendsto.comp hPN
  have hy : Tendsto (fun n => Y (pN n)) atTop (𝓝 (Y p)) := tendsto_pi_nhds.mpr fun i =>
    (continuousAt_glGibbsEndpoint ((hp b).2 (l+i.val))).tendsto.comp hPN
  have hL : Tendsto (fun n => L (pN n)) atTop (𝓝 (L p)) :=
    (continuousAt_glGibbsWall_of_pos fun t => (hp t.val).2 (l+k)).tendsto.comp hPN
  have hU : (U p = none ∧ ∀ n, U (pN n) = none) ∨
      ∃ (vN : ℕ → C(Window a b, ℝ)) (v : C(Window a b, ℝ)),
        U p = some v ∧ (∀ n, U (pN n) = some (vN n)) ∧ Tendsto vN atTop (𝓝 v) := by
    by_cases hl : l = 0
    · exact Or.inl ⟨by simp [U, hl], fun n => by simp [U, hl]⟩
    · refine Or.inr ⟨fun n => glGibbsWall (pN n) (l-1) a b, glGibbsWall p (l-1) a b,
        by simp [U, hl], fun n => by simp [U, hl], ?_⟩
      exact (continuousAt_glGibbsWall_of_pos fun t => (hp t.val).2 (l-1)).tendsto.comp hPN
  have hsx : StrictAnti (X p) := fun _ _ hij => hlog a _ _ (Nat.add_lt_add_left hij l)
  have hsy : StrictAnti (Y p) := fun _ _ hij => hlog b _ _ (Nat.add_lt_add_left hij l)
  have hwall (i : ℕ) (t : Window a b) :
      glGibbsWall p i a b t = logCoordinate p i t.val :=
    glGibbsWall_apply (fun u => (hp u.val).2 i) t
  have hlo (i : Fin k) :
      L p ⟨a, le_rfl, hab.le⟩ < X p i ∧ L p ⟨b, hab.le, le_rfl⟩ < Y p i := by
    change glGibbsWall p (l+k) a b ⟨a, le_rfl, hab.le⟩ < X p i ∧
      glGibbsWall p (l+k) a b ⟨b, hab.le, le_rfl⟩ < Y p i
    rw [hwall, hwall]
    exact ⟨hlog a _ _ (Nat.add_lt_add_left i.isLt l), hlog b _ _ (Nat.add_lt_add_left i.isLt l)⟩
  have hup (v : C(Window a b, ℝ)) (hv : U p = some v) (i : Fin k) :
      X p i < v ⟨a, le_rfl, hab.le⟩ ∧ Y p i < v ⟨b, hab.le, le_rfl⟩ := by
    by_cases hl : l = 0
    · simp [U, hl] at hv
    · have hv' : glGibbsWall p (l-1) a b = v := by simpa [U, hl] using hv
      rw [← hv', hwall, hwall]
      exact ⟨hlog a _ _ (by omega), hlog b _ _ (by omega)⟩
  have hs : {q | bridgeStrictAvoidance (L p) (U p) q} = avoiding p l k a b := by
    ext q
    exact glGibbsStrictAvoidance_iff p l k a b (fun t => (hp t.val).2) q
  have hpos : bridges interiorBridgeWienerLaw a b (X p) (Y p)
      {q | bridgeStrictAvoidance (L p) (U p) q} ≠ 0 := by
    rw [hs]
    exact (glGibbsAvoidance_pos p l k hab hp).ne'
  simp only [glGibbsConditionalKernel_apply]
  exact tendsto_condBridgeStrictAvoidance_integral interiorBridgeWienerLaw
    interiorBridgeWienerLaw_brownian hab hx hy hsx hsy hL hU hlo hup hpos f hf hf.measurable hC
    (fun q => by simpa only [Real.norm_eq_abs] using hb q)

/-- Testing against any bounded continuous exterior score, the
finite bridge conditional identity passes to the strict limiting law. -/
theorem glGibbsContinuousTest_of_weak {μN : ℕ → PathLaw UpsilonPlus}
    {μ : PathLaw UpsilonPlus} (hμ : Tendsto μN atTop (𝓝 μ))
    (hstrict : ∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)), ∀ t : Time, strictPositive (p t).val.1)
    (l k : ℕ) {a b : Time} (hab : a < b)
    {f : BridgePaths a b k → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hfB : ∀ q, ‖f q‖ ≤ C)
    {G : Path UpsilonPlus → ℝ} (hG : Continuous G)
    {D : ℝ} (hD : 0 ≤ D) (hGB : ∀ p, ‖G p‖ ≤ D)
    (hfinite : ∀ᶠ n : ℕ in atTop,
      (∫ p, G p * f (positiveLogWindow l k a b p) ∂(μN n : Measure (Path UpsilonPlus))) =
      ∫ p, G p * (∫ q, f q ∂glGibbsConditionalKernel l k a b p)
        ∂(μN n : Measure (Path UpsilonPlus))) :
    (∫ p, G p * f (positiveLogWindow l k a b p) ∂(μ : Measure (Path UpsilonPlus))) =
      ∫ p, G p * (∫ q, f q ∂glGibbsConditionalKernel l k a b p)
        ∂(μ : Measure (Path UpsilonPlus)) := by
  let : PolishSpace (Path UpsilonPlus) := ISDE.polishSpace_path _
  have hL : ∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)),
      ContinuousAt (fun p => G p * f (positiveLogWindow l k a b p)) p :=
    hstrict.mono fun p hp => by
      have hP : p ∈ positiveLogWindowDomain l k a b := fun i t => (hp t.val).2 (l+i.val)
      exact hG.continuousAt.mul (hf.continuousAt.comp
        ((continuousOn_positiveLogWindow l k a b).continuousAt
          ((isOpen_positiveLogWindowDomain l k a b).mem_nhds hP)))
  have hR : ∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)),
      ContinuousAt (fun p => G p * (∫ q, f q ∂glGibbsConditionalKernel l k a b p)) p :=
    hstrict.mono fun p hp =>
      hG.continuousAt.mul (continuousAt_glGibbsConditionalIntegral l k hab hp hf hC hfB)
  have hLm := hG.measurable.mul (hf.measurable.comp (measurable_positiveLogWindow l k a b))
  have hRf := (measurable_glGibbsConditionalIntegral l k a b hf.measurable).mono
    (glGibbsExterior_le l k a b) le_rfl
  have hLB (p : Path UpsilonPlus) : ‖G p * f (positiveLogWindow l k a b p)‖ ≤ D * C := by
    rw [norm_mul]
    exact mul_le_mul (hGB p) (hfB _) (norm_nonneg _) hD
  have hRB (p : Path UpsilonPlus) :
      ‖G p * (∫ q, f q ∂glGibbsConditionalKernel l k a b p)‖ ≤ D * C := by
    rw [norm_mul]
    exact mul_le_mul (hGB p) (norm_glGibbsConditionalIntegral_le l k a b hC hfB p)
      (norm_nonneg _) hD
  have hLt := tendsto_integral_of_weak_of_ae_continuousAt hμ hLm hL _ (mul_nonneg hD hC) hLB
  have hRt := tendsto_integral_of_weak_of_ae_continuousAt hμ (hG.measurable.mul hRf) hR _
    (mul_nonneg hD hC) hRB
  exact tendsto_nhds_unique (hLt.congr' hfinite) hRt

end GLNSpde
