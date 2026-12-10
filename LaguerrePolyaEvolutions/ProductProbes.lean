module

public import LaguerrePolyaEvolutions.ReciprocalProbes
public import GLNSpde.Entire.PositiveCompact
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The finite product probes (31), (35), and their point-separating class in
Proposition 3.5 of arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

instance : PolishSpace EPlus := by
  let _ : PolishSpace UpsilonPlus := GLNSpde.isClosed_positiveStates.polishSpace
  exact GLNSpde.positiveCanonicalHomeomorph.symm.isClosedEmbedding.polishSpace

instance : PolishSpace E := GLNSpde.signedLPHomeomorphOV.isClosedEmbedding.polishSpace

noncomputable def positiveProductProbe {n : ℕ} (g : EPlus) (s : Fin n → ℝ) : ℝ :=
  ∏ i, positiveProbe g (s i)

noncomputable def signedProductProbe {n : ℕ} (g : E) (u : Fin n → ℝ) : ℂ :=
  ∏ i, signedProbe g (u i)

theorem positiveProductProbe_nonneg {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) : 0 ≤ positiveProductProbe g s :=
  Finset.prod_nonneg fun i _ => (positiveProbe_pos g (s i) (hs i)).le

theorem positiveProductProbe_le_one {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) : positiveProductProbe g s ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => (positiveProbe_pos g (s i) (hs i)).le)
    (fun i _ => positiveProbe_le_one g (s i) (hs i))

theorem norm_signedProductProbe_le_one {n : ℕ} (g : E) (u : Fin n → ℝ) :
    ‖signedProductProbe g u‖ ≤ 1 := by
  rw [signedProductProbe, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_signedProbe_le_one g (u i))

theorem continuous_positiveProductProbe {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Continuous (fun g => positiveProductProbe g s) :=
  continuous_finsetProd _ fun i _ => continuous_positiveProbe (s i) (hs i)

theorem continuous_signedProductProbe {n : ℕ} (u : Fin n → ℝ) :
    Continuous (fun g => signedProductProbe g u) :=
  continuous_finsetProd _ fun i _ => continuous_signedProbe (u i)

abbrev PositiveRational := {s : ℚ // 0 < s}
abbrev NonzeroRational := {u : ℚ // u ≠ 0}

/-- The positive probe coordinates on the rational arguments of Proposition 3.5. -/
noncomputable def positiveRationalProbes (g : EPlus) (s : PositiveRational) : ℝ :=
  positiveProbe g (s.1 : ℝ)

/-- The signed probe coordinates on the nonzero rational arguments of Proposition 3.5. -/
noncomputable def signedRationalProbes (g : E) (u : NonzeroRational) : ℂ :=
  signedProbe g (u.1 : ℝ)

private def q (n : ℕ) : ℚ := 1 + 1 / ((n : ℚ) + 1)

private lemma q_pos (n : ℕ) : 0 < q n := by
  unfold q
  positivity

private lemma q_ne_one (n : ℕ) : q n ≠ 1 := by
  have h : 0 < (1 : ℚ) / ((n : ℚ) + 1) := by positivity
  unfold q
  linarith

private lemma q_tendsto : Tendsto (fun n => (q n : ℂ)) atTop (𝓝 1) := by
  simpa [q] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add 1

private lemma entire_eq_of_tendsto {f g : Entire} {w : ℕ → ℂ} {z : ℂ}
    (hw : Tendsto w atTop (𝓝 z)) (hne : ∀ n, w n ≠ z) (he : ∀ n, f.1 (w n) = g.1 (w n)) :
    f = g := by
  have hf : AnalyticOnNhd ℂ (f.1 : ℂ → ℂ) univ := fun x _ => f.2.analyticAt x
  have hg : AnalyticOnNhd ℂ (g.1 : ℂ → ℂ) univ := fun x _ => g.2.analyticAt x
  have hclose : z ∈ closure ({w | f.1 w = g.1 w} \ {z}) :=
    mem_closure_of_tendsto hw (Eventually.of_forall fun n => ⟨he n, hne n⟩)
  exact Subtype.ext (ContinuousMap.ext fun x =>
    hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_univ (mem_univ z) hclose (mem_univ x))

theorem injective_positiveRationalProbes : Function.Injective positiveRationalProbes := by
  intro f g he
  apply Subtype.ext
  apply entire_eq_of_tendsto q_tendsto.neg
  · intro n hn
    apply q_ne_one n (Rat.cast_injective (α := ℂ) _)
    simpa using neg_injective hn
  · intro n
    have h := inv_injective (congrFun he ⟨q n, q_pos n⟩)
    have hcast : ((q n : ℝ) : ℂ) = (q n : ℂ) := RCLike.ofReal_ratCast (K := ℂ) (q n)
    rw [← hcast]
    rw [positive_eval_neg_real, positive_eval_neg_real]
    exact congrArg Complex.ofReal (by
      simpa only [positiveRationalProbes, positiveProbe, positive_eval_neg_real, Complex.ofReal_re]
        using h)

theorem injective_signedRationalProbes : Function.Injective signedRationalProbes := by
  intro f g he
  apply Subtype.ext
  have hq : Tendsto (fun n => Complex.I * (q n : ℂ)) atTop (𝓝 Complex.I) := by
    simpa using q_tendsto.const_mul Complex.I
  apply entire_eq_of_tendsto hq
  · intro n hn
    apply q_ne_one n (Rat.cast_injective (α := ℂ) _)
    have h : Complex.I * (q n : ℂ) = Complex.I * 1 := by simpa using hn
    simpa using mul_left_cancel₀ Complex.I_ne_zero h
  · intro n
    have hn : q n ≠ 0 := (q_pos n).ne'
    have h := inv_injective (congrFun he ⟨q n, hn⟩)
    change f.1.1 (Complex.I * ((q n : ℝ) : ℂ)) = g.1.1 (Complex.I * ((q n : ℝ) : ℂ)) at h
    rwa [show ((q n : ℝ) : ℂ) = (q n : ℂ) from RCLike.ofReal_ratCast (K := ℂ) (q n)] at h

theorem measurableEmbedding_positiveRationalProbes : MeasurableEmbedding positiveRationalProbes :=
  (continuous_pi fun s : PositiveRational => continuous_positiveProbe (s.1 : ℝ)
    (Rat.cast_nonneg.mpr s.2.le)).measurableEmbedding injective_positiveRationalProbes

theorem measurableEmbedding_signedRationalProbes : MeasurableEmbedding signedRationalProbes :=
  (continuous_pi fun u : NonzeroRational => continuous_signedProbe (u.1 : ℝ)).measurableEmbedding
    injective_signedRationalProbes

end LaguerrePolyaEvolutions
