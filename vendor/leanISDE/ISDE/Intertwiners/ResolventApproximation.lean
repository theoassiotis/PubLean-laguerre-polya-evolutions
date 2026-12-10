import ISDE.Intertwiners.LaplaceResolvent

/-! The resolvent step from generator graph approximation to semigroup
convergence, as in the setting of Ethier–Kurtz, Chapter 1, Theorem 6.1. -/

open Filter Set
open scoped Topology

namespace ISDE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : ℕ → Type*} [∀ n, NormedAddCommGroup (U n)] [∀ n, NormedSpace ℝ (U n)]
variable {P : Time → V →L[ℝ] V} {Pn : ∀ n, Time → U n →L[ℝ] U n}
variable {C : Submodule ℝ V} {Cn : ∀ n, Submodule ℝ (U n)}
variable {π : ∀ n, V →L[ℝ] U n}

/-- Core graph approximation implies resolvent convergence on all
arguments. The comparison maps and the resolvents at shift one are
contractions. The argument uses the finite and limiting graph identities. -/
theorem tendsto_resolvent_of_approximatesGeneratorCore
    (R : GeneratorResolvent P 1) (Rn : ∀ n, GeneratorResolvent (Pn n) 1)
    (hR : ∀ x, ‖R.map x‖ ≤ ‖x‖) (hRn : ∀ n x, ‖(Rn n).map x‖ ≤ ‖x‖)
    (hπ : ∀ n x, ‖π n x‖ ≤ ‖x‖) (hC : IsGeneratorCore P C)
    (hA : ∀ f ∈ C, ∀ g, HasGeneratorValue P f g → ApproximatesGeneratorGraph Pn Cn π f g)
    (y : V) : Tendsto (fun n => ‖(Rn n).map (π n y) - π n (R.map y)‖) atTop (𝓝 0) := by
  let err (n : ℕ) (z : V) := (Rn n).map (π n z) - π n (R.map z)
  have hcore (z : V) (hz : R.map z ∈ C) :
      Tendsto (fun n => ‖err n z‖) atTop (𝓝 0) := by
    let f := R.map z
    let g := f - z
    have hgen : HasGeneratorValue P f g := by simpa only [f, g, one_smul] using R.hasValue z
    obtain ⟨fn, gn, _, hgen_n, hf, hg⟩ := hA f hz g hgen
    have hzfg : z = f-g := by unfold g; rw [sub_sub_cancel]
    have hRn_f (n : ℕ) : (Rn n).map (fn n-gn n) = fn n := by
      simpa only [one_smul] using (Rn n).recover (hgen_n n)
    have herr (n : ℕ) : ‖err n z‖ ≤ 2*‖fn n-π n f‖ + ‖gn n-π n g‖ := by
      have h1 : err n z = (Rn n).map (π n z-(fn n-gn n))+(fn n-π n f) := by
        unfold err
        rw [map_sub, hRn_f n]
        change (Rn n).map (π n z) - π n f = _
        abel
      have h2 : π n z - (fn n-gn n) = -(fn n-π n f) + (gn n-π n g) := by
        rw [hzfg, map_sub]
        abel
      have h3 := (norm_add_le ((Rn n).map (π n z-(fn n-gn n))) (fn n-π n f)).trans
        (add_le_add (hRn n _) le_rfl)
      have h4 := norm_add_le (-(fn n-π n f)) (gn n-π n g)
      rw [← h1, h2] at h3
      rw [norm_neg] at h4
      linarith
    refine squeeze_zero (fun _ => norm_nonneg _) herr ?_
    simpa only [mul_zero, zero_add] using (hf.const_mul (2 : ℝ)).add hg
  have hLip (n : ℕ) (a b : V) : ‖err n a - err n b‖ ≤ 2*‖a-b‖ := by
    have he : err n a - err n b = err n (a-b) := by
      simp only [err, map_sub]
      abel
    rw [he]
    change ‖(Rn n).map (π n (a-b)) - π n (R.map (a-b))‖ ≤ _
    have h := (norm_sub_le ((Rn n).map (π n (a-b))) (π n (R.map (a-b)))).trans
      (add_le_add ((hRn n _).trans (hπ n _)) ((hπ n _).trans (hR _)))
    linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp (hC.dense_resolventTests R y) (ε/4) (by positivity)
  have hz' : R.map z ∈ C := hz
  have hlimit := Metric.tendsto_nhds.mp (hcore z hz') (ε/2) (by positivity)
  filter_upwards [hlimit] with n hn
  rw [dist_eq_norm] at hd
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hn ⊢
  change ‖err n y‖ < ε
  have hh := (dist_triangle (err n y) (err n z) 0)
  simp only [dist_eq_norm, sub_zero] at hh
  linarith [hLip n y z]

end ISDE
