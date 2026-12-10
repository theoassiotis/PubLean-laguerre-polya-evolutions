import GLNSpde.Entire.HuaPickrellSPDECatalogueWindow
import GLNSpde.Entire.HuaPickrellSPDEJetExhaustion

/-! The same catalogue and stopping interval for the two zero tests and
their product. A diagonal pair uses one contour for both factors. -/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace GLNSpde
open Draft

def huaPickrellJointContourCatalogue (i j : ZeroIndex) : ℕ → C(LP (1/2), ℝ) :=
  if i = j then huaPickrellSingleContourCatalogue i else huaPickrellPairContourCatalogue i j

def huaPickrellJointContours (i j : ZeroIndex) (k : ℕ) :
    HuaPickrellRationalContour × HuaPickrellRationalContour :=
  if i = j then
    let C := huaPickrellContourEnumeration HuaPickrellRationalContour k
    (C, C)
  else huaPickrellContourEnumeration (HuaPickrellRationalContour × HuaPickrellRationalContour) k

private def hpJointContourSize (i j : ZeroIndex) (k : ℕ) : ℝ :=
  let CD := huaPickrellJointContours i j k
  ‖huaPickrellContourCenter i CD.1‖ + huaPickrellContourRadius CD.1 +
    (‖huaPickrellContourCenter j CD.2‖ + huaPickrellContourRadius CD.2)

private theorem hpJointContourSize_nonneg (i j : ZeroIndex) (k : ℕ) :
    0 ≤ hpJointContourSize i j k := by
  unfold hpJointContourSize
  exact add_nonneg (add_nonneg (norm_nonneg _) (huaPickrellContourRadius_pos _).le)
    (add_nonneg (norm_nonneg _) (huaPickrellContourRadius_pos _).le)

/-- A deterministic ball covers every pair in the finite catalogue,
with room for a unit spectral disk around either circle. -/
def hpJointContourSpectralRadius (i j : ZeroIndex) (K : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range (K + 1), hpJointContourSize i j k

theorem hpJointContourSpectralRadius_bound (i j : ZeroIndex) {K k : ℕ} (hk : k ≤ K) :
    let CD := huaPickrellJointContours i j k
    ∀ z ∈ sphere (huaPickrellContourCenter i CD.1) (huaPickrellContourRadius CD.1) ∪
        sphere (huaPickrellContourCenter j CD.2) (huaPickrellContourRadius CD.2),
      ‖z‖ + 1 ≤ hpJointContourSpectralRadius i j K := by
  intro CD z hz
  have hsum : hpJointContourSize i j k ≤ ∑ l ∈ Finset.range (K+1), hpJointContourSize i j l :=
    Finset.single_le_sum (fun l _ => hpJointContourSize_nonneg i j l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hzsize : ‖z‖ ≤ hpJointContourSize i j k := by
    rcases hz with hz | hz
    · rw [← abs_of_pos (huaPickrellContourRadius_pos CD.1)] at hz
      exact ((norm_le_center_add_radius hz).trans_eq
        (congrArg (_ + ·) (abs_of_pos (huaPickrellContourRadius_pos CD.1)))).trans (le_add_of_nonneg_right
        (add_nonneg (norm_nonneg _) (huaPickrellContourRadius_pos CD.2).le))
    · rw [← abs_of_pos (huaPickrellContourRadius_pos CD.2)] at hz
      exact ((norm_le_center_add_radius hz).trans_eq
        (congrArg (_ + ·) (abs_of_pos (huaPickrellContourRadius_pos CD.2)))).trans (le_add_of_nonneg_left
        (add_nonneg (norm_nonneg _) (huaPickrellContourRadius_pos CD.1).le))
  unfold hpJointContourSpectralRadius
  linarith

/-- The joint catalogue exhausts compact time intervals for every pair,
including equal labels, under the paper's Assumption 1.7. -/
theorem ae_tendsto_huaPickrellJointCatalogueClocks (μ : PathLaw (LP (1/2)))
    (hμ : assumption17 μ) :
    ∀ᵐ p ∂μ.toMeasure, ∀ i j,
      Tendsto (fun N => huaPickrellGrowingCatalogueClocks (huaPickrellJointContourCatalogue i j) N p)
        atTop atTop := by
  filter_upwards [ae_tendsto_huaPickrellGrowingCatalogueClocks μ hμ] with p hp i j
  by_cases he : i = j
  · simpa only [huaPickrellJointContourCatalogue, if_pos he] using hp.1 i
  · simpa only [huaPickrellJointContourCatalogue, if_neg he] using hp.2 i j he

/-- The actual signed SPDE yields each window test from the joint
catalogue. On the diagonal a single isolating circle gives both factors. -/
theorem hpSPDE_jointCatalogueWindow_zeroStoppedTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ)
    (hLabels : ∀ᵐ p ∂μ.toMeasure, obeysAssumption17 p (roots p))
    (i j : ZeroIndex) (K n k : ℕ) (hk : k ≤ K) (T : Time) (N : ℝ≥0) :
    let L := hpJointContourSpectralRadius i j K
    let margins := huaPickrellJointContourCatalogue i j
    let τ := hpCompactJetStop s L N (fun _ => 1) T
    let E := hpCatalogueWindowEvent margins K n k T τ (hpCompactJetStartEvent s L N (fun _ => 1))
    let a := hpCatalogueWindowStart margins K n T τ
    let b := hpCatalogueWindowStop margins K n T τ
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  intro L margins τ E a b
  have hL := hpJointContourSpectralRadius_bound i j hk
  dsimp only [E, a, b, margins]
  by_cases he : i = j
  · subst j
    let C := huaPickrellContourEnumeration HuaPickrellRationalContour k
    simp only [huaPickrellJointContours, if_pos rfl] at hL
    simp only [huaPickrellJointContourCatalogue, if_pos rfl]
    refine hpSPDE_catalogueWindow_zeroStoppedTests hSPDE roots hLabels i i
      (huaPickrellSingleContourCatalogue i) K n k T 1 zero_lt_one L N
      (huaPickrellContourRadius_pos C).le (huaPickrellContourRadius_pos C).le hL ?_
    intro p
    dsimp only
    intro hSel hAct u hu
    constructor
    · have hFloor := huaPickrellSingleLocalContourSwitch_floor
        (p := p) (i := i) (T := T) (N := K) (n := n) (u := u) hAct hu
      rw [hSel] at hFloor
      exact fun z hz => hz.elim (hFloor z) (hFloor z)
    · intro h
      have hIso := huaPickrellSingleLocalContourSwitch_isolates
        (i := i) (T := T) (N := K) (n := n) h hAct hu
      rw [hSel] at hIso
      exact ⟨hIso, hIso⟩
  · simp only [huaPickrellJointContours, if_neg he] at hL
    simp only [huaPickrellJointContourCatalogue, if_neg he]
    exact hpSPDE_pairCatalogueWindow_zeroStoppedTests hSPDE roots hLabels i j K n k T 1
        zero_lt_one L N hL

end GLNSpde
