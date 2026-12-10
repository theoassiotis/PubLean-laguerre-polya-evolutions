module

public import OrbitalBeta.Foundations.DixonAndersonConstruction
public import OrbitalBeta.Foundations.WeightedRoots
public import OrbitalBeta.Foundations.WeightedRootContinuity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations

lemma weightedRootExistence (N : ℕ) : WeightedRootExistence N :=
  fun b w hw hs => weightedRoots_exists b w hw hs

/-- Fully constructed links; the source convention is theta=beta/2. -/
def dixonAnderson (θ : Theta) : Links :=
  linksOfRootExistence (fun N _ => weightedRootExistence N) θ

theorem dixonAnderson_spec (θ : Theta) : IsDixonAnderson θ (dixonAnderson θ) :=
  linksOfRootExistence_spec (fun N _ => weightedRootExistence N) θ



theorem existsUnique_dixonAnderson (θ : Theta) : ∃! K : Links, IsDixonAnderson θ K :=
  existsUnique_dixonAnderson_of_rootExistence (fun N _ => weightedRootExistence N) θ

instance dixonAnderson_isMarkov (θ : Theta) (n : ℕ) :
    IsMarkovKernel (dixonAnderson θ n) := by
  change IsMarkovKernel (weightedRootKernel (n+1) (weightedRootExistence (n+1)) θ)
  infer_instance

/-- Weak continuity includes every collision stratum and both parameter regimes. -/
theorem dixonAnderson_feller (θ : Theta) (n : ℕ) :
    Continuous (fun b : Row (n+2) => (dixonAnderson θ n b).toProbabilityMeasure) :=
  continuous_weightedRootKernel_probabilityMeasure (n+1) (weightedRootExistence (n+1)) θ

def constantRow (N : ℕ) (c : ℝ) : Row N := ⟨fun _ => c, fun _ _ _ => le_rfl⟩

/-- An all-equal upper row gives the correct Dirac fiber, for every theta.
The raw strict-state density is not used at this collision. -/
theorem dixonAnderson_collapsed {θ : Theta} {K : Links} (hK : IsDixonAnderson θ K)
    (n : ℕ) (b : Row (n+2)) (c : ℝ) (hb : ∀ j, b.val j = c) :
    K n b = Measure.dirac (constantRow (n+1) c) := by
  have : IsProbabilityMeasure (K n b) := (hK.1 n).isProbabilityMeasure b
  have he : (id : Row (n+1) → Row (n+1)) =ᵐ[K n b]
      (fun _ => constantRow (n+1) c) := by
    filter_upwards [(hK.2 n b).1] with a ha
    apply Subtype.ext
    funext i
    have hi := ha i
    rw [hb i.succ, hb i.castSucc] at hi
    exact le_antisymm hi.2 hi.1
  have hmap : Measure.map (id : Row (n+1) → Row (n+1)) (K n b) =
      Measure.map (fun _ : Row (n+1) => constantRow (n+1) c) (K n b) :=
    Measure.map_congr he
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using hmap

end OrbitalBeta
