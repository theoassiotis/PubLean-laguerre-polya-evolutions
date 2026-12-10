module

public import OrbitalBeta.Foundations.FiniteBottomLaw

/-! Compact support of the actual finite bottom law and of the Dirichlet
weighted trace. Weak decreasing rows and repeated entries are allowed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem interlaces_entry_mem_Icc {n : ℕ} {a : Row (n+1)} {b : Row (n+2)}
    (h : Interlaces a b) (i : Fin (n+1)) :
    a.val i ∈ Set.Icc (b.val (Fin.last (n+1))) (b.val 0) := by
  exact ⟨(b.property (Fin.le_last i.succ)).trans (h i).1,
    (h i).2.trans (b.property (Fin.zero_le i.castSucc))⟩

theorem bottomValue_mem_Icc : ∀ (n : ℕ) (p : OrbitalPrefix (n+1)),
    PrefixInterlaces (n+1) p →
    bottomValue n p ∈ Set.Icc (p.2.val (Fin.last n)) (p.2.val 0) := by
  intro n
  induction n with
  | zero =>
      intro p _
      simp only [bottomValue, Fin.last_zero, Set.mem_Icc, le_refl, and_self]
  | succ n ih =>
      intro p hp
      have hl := ih p.1 hp.1
      have hlo := interlaces_entry_mem_Icc hp.2 (Fin.last n)
      have hhi := interlaces_entry_mem_Icc hp.2 0
      exact ⟨hlo.1.trans hl.1, hl.2.trans hhi.2⟩

theorem finiteBottomKernel_ae_mem_Icc (θ : Theta) (n : ℕ) (b : Row (n+1)) :
    ∀ᵐ x ∂finiteBottomKernel θ n b,
      x ∈ Set.Icc (b.val (Fin.last n)) (b.val 0) := by
  rw [finiteBottomKernel_apply]
  apply (ae_map_iff (measurable_bottomValue n).aemeasurable measurableSet_Icc).mpr
  filter_upwards [orbitalBetaPrefix_ae_interlaces θ n b,
    finiteOrbital_top_ae (OrbitalBeta.dixonAnderson θ) n b] with p hp htop
  simpa only [htop, Set.mem_Icc] using bottomValue_mem_Icc n p hp

theorem weightedTrace_mem_Icc {N : ℕ} (x w : Fin N → ℝ) (l u : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, x i ∈ Set.Icc l u) : weightedTrace x w ∈ Set.Icc l u := by
  constructor
  · calc
      l = ∑ i, w i * l := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ weightedTrace x w := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hx i).1 (hw i)
  · calc
      weightedTrace x w ≤ ∑ i, w i * u := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hx i).2 (hw i)
      _ = u := by rw [← Finset.sum_mul, hs, one_mul]

theorem dirichletTrace_ae_mem_Icc (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) :
    ∀ᵐ x ∂Measure.map (weightedTrace b.val) (dirichletWeights (n+1) t),
      x ∈ Set.Icc (b.val (Fin.last n)) (b.val 0) := by
  apply (ae_map_iff (measurable_weightedTrace b.val).aemeasurable measurableSet_Icc).mpr
  filter_upwards [dirichletWeights_ae_pos (Nat.succ_pos n) t,
    dirichletWeights_ae_sum (Nat.succ_pos n) t] with w hw hs
  exact weightedTrace_mem_Icc b.val w _ _ (fun i => (hw i).le) hs
    (fun i => ⟨b.property (Fin.le_last i), b.property (Fin.zero_le i)⟩)

end OrbitalBeta.Foundations
