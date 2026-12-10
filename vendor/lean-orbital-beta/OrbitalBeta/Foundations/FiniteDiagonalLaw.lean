module

public import OrbitalBeta.Foundations.DirichletTraceBranching
public import OrbitalBeta.Foundations.OrbitalPrefixTopology

/-! Every individual diagonal of an actual finite orbital-beta prefix has the
same Dirichlet trace law. This is a statement about scalar marginals only;
no joint exchangeability or independence assertion is made. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft



def prefixDiagonal : (n : ℕ) → Fin (n+1) → OrbitalPrefix (n+1) → ℝ
  | 0, _, p => p.2.val 0
  | n+1, i, p => Fin.lastCases (rowSum p.2-rowSum p.1.2)
      (fun j => prefixDiagonal n j p.1) i

@[simp] lemma prefixDiagonal_castSucc (n : ℕ) (i : Fin (n+1))
    (p : OrbitalPrefix (n+2)) :
    prefixDiagonal (n+1) i.castSucc p = prefixDiagonal n i p.1 := by
  simp only [prefixDiagonal, Fin.lastCases_castSucc]

@[simp] lemma prefixDiagonal_last (n : ℕ) (p : OrbitalPrefix (n+2)) :
    prefixDiagonal (n+1) (Fin.last (n+1)) p = rowSum p.2-rowSum p.1.2 := by
  simp only [prefixDiagonal, Fin.lastCases_last]

lemma prefixDiagonal_castSucc_fun (n : ℕ) (i : Fin (n+1)) :
    prefixDiagonal (n+1) i.castSucc = prefixDiagonal n i ∘ Prod.fst := by
  funext p
  exact prefixDiagonal_castSucc n i p

lemma prefixDiagonal_last_fun (n : ℕ) :
    prefixDiagonal (n+1) (Fin.last (n+1)) =
      (fun p : OrbitalPrefix (n+2) => rowSum p.2-rowSum p.1.2) := by
  funext p
  exact prefixDiagonal_last n p

lemma continuous_prefixDiagonal : ∀ (n : ℕ) (i : Fin (n+1)), Continuous (prefixDiagonal n i)
  | 0, _ => (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  | n+1, i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [prefixDiagonal_last_fun]
        exact ((continuous_rowSum (n+2)).comp
          (continuous_snd : Continuous (Prod.snd : OrbitalPrefix (n+2) → Row (n+2)))).sub
            ((continuous_rowSum (n+1)).comp
              (continuous_snd.comp (continuous_fst : Continuous
                (Prod.fst : OrbitalPrefix (n+2) → OrbitalPrefix (n+1)))))
      · rw [prefixDiagonal_castSucc_fun]
        exact (continuous_prefixDiagonal n j).comp continuous_fst

lemma measurable_prefixDiagonal (n : ℕ) (i : Fin (n+1)) : Measurable (prefixDiagonal n i) :=
  (continuous_prefixDiagonal n i).measurable

 
lemma prefixDiagonal_arrayPrefix : ∀ (n : ℕ) (i : Fin (n+1)) (a : Draft.Array),
    prefixDiagonal n i (arrayPrefix n a) = Draft.diagonal a i.val := by
  intro n
  induction n with
  | zero =>
      intro i a
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp only [prefixDiagonal, arrayPrefix_top]
      change (a 0).val 0 = rowSum (a 0)
      exact (Fin.sum_univ_one (fun j : Fin 1 => (a 0).val j)).symm
  | succ n ih =>
      intro i a
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [prefixDiagonal_last, arrayPrefix_top, arrayPrefix_lower, arrayPrefix_top]
        rfl
      · rw [prefixDiagonal_castSucc, arrayPrefix_lower, ih]
        rfl

/-- Removing the upper row preserves every earlier individual diagonal marginal. -/
lemma orbitalBetaPrefix_map_prefixDiagonal_castSucc (t : PositiveTheta) (n : ℕ)
    (i : Fin (n+1)) :
    (orbitalBetaPrefix (.finite t) (n+1)).map (prefixDiagonal (n+1) i.castSucc) =
      ((orbitalBetaPrefix (.finite t) n).map (prefixDiagonal n i)) ∘ₖ
        OrbitalBeta.dixonAnderson (.finite t) n := by
  rw [prefixDiagonal_castSucc_fun]
  change (finiteOrbital (OrbitalBeta.dixonAnderson (.finite t)) (n+1)).map
    (prefixDiagonal n i ∘ Prod.fst) = _
  rw [Kernel.map_comp_right _ measurable_fst (measurable_prefixDiagonal n i),
    finiteOrbital_lower, Kernel.map_comp]
  rfl

/-- The final diagonal is the actual one-step lost trace. -/
lemma orbitalBetaPrefix_map_prefixDiagonal_last (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) :
    Measure.map (prefixDiagonal (n+1) (Fin.last (n+1)))
      (orbitalBetaPrefix (.finite t) (n+1) b) = dirichletTraceKernel t (n+1) b := by
  have hm : Measurable (fun p : OrbitalPrefix (n+2) => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hpred : Measure.map (fun p : OrbitalPrefix (n+2) => p.1.2)
      (orbitalBetaPrefix (.finite t) (n+1) b) = OrbitalBeta.dixonAnderson (.finite t) n b := by
    rw [← Kernel.map_apply _ hm, orbitalBetaPrefix, finiteOrbital_predecessor]
  have he : prefixDiagonal (n+1) (Fin.last (n+1)) =ᵐ[
      orbitalBetaPrefix (.finite t) (n+1) b] (fun p => rowSum b-rowSum p.1.2) := by
    filter_upwards [finiteOrbital_top_ae (OrbitalBeta.dixonAnderson (.finite t)) (n+1) b]
      with p hp
    rw [prefixDiagonal_last, hp]
  rw [Measure.map_congr he]
  change Measure.map ((fun a : Row (n+1) => rowSum b-rowSum a) ∘
    (fun p : OrbitalPrefix (n+2) => p.1.2)) _ = _
  rw [← Measure.map_map (measurable_lostTrace b) hm, hpred, dixonAnderson_map_trace]
  rfl

/-- Every diagonal has the same actual Dirichlet trace kernel, with no
restriction on upper signs, weak ties or the positive theta. -/
theorem orbitalBetaPrefix_map_prefixDiagonal (t : PositiveTheta) :
    ∀ (n : ℕ) (i : Fin (n+1)),
      (orbitalBetaPrefix (.finite t) n).map (prefixDiagonal n i) = dirichletTraceKernel t n := by
  intro n
  induction n with
  | zero =>
      intro i
      ext b : 1
      rw [Kernel.map_apply _ (measurable_prefixDiagonal 0 i)]
      simpa only [finiteBottomKernel_apply, prefixDiagonal, bottomValue,
        dirichletTraceKernel_apply] using finiteBottomKernel_zero_dirichlet t b
  | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · ext b : 1
        rw [Kernel.map_apply _ (measurable_prefixDiagonal (n+1) (Fin.last (n+1)))]
        exact orbitalBetaPrefix_map_prefixDiagonal_last t n b
      · rw [orbitalBetaPrefix_map_prefixDiagonal_castSucc, ih j,
          dirichletTraceKernel_comp_dixonAnderson]

/-- Every INDIVIDUAL diagonal in an actual finite orbital prefix has the
Dirichlet weighted-upper-row law. This does not assert a joint law. -/
theorem map_prefixDiagonal_orbitalBetaPrefix (t : PositiveTheta) (n : ℕ)
    (b : Row (n+1)) (i : Fin (n+1)) :
    Measure.map (prefixDiagonal n i) (orbitalBetaPrefix (.finite t) n b) =
      Measure.map (weightedTrace b.val) (dirichletWeights (n+1) t) := by
  have h := congrArg (fun κ : Kernel (Row (n+1)) ℝ => κ b)
    (orbitalBetaPrefix_map_prefixDiagonal t n i)
  simpa only [Kernel.map_apply _ (measurable_prefixDiagonal n i), dirichletTraceKernel_apply] using h

end OrbitalBeta.Foundations
