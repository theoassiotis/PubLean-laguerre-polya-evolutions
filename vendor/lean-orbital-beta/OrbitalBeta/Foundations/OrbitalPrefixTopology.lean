module

public import OrbitalBeta.Foundations.OrbitalConditionalExpectation



@[expose] public section
noncomputable section
namespace OrbitalBeta.Foundations
open Draft MeasureTheory

@[reducible] instance orbitalPrefixTopologicalSpace :
    (N : ℕ) → TopologicalSpace (OrbitalPrefix N)
  | 0 => inferInstanceAs (TopologicalSpace Unit)
  | N+1 =>
      letI := orbitalPrefixTopologicalSpace N
      inferInstanceAs (TopologicalSpace (OrbitalPrefix N × Row (N+1)))

instance orbitalPrefixPolishSpace : (N : ℕ) → PolishSpace (OrbitalPrefix N)
  | 0 => inferInstanceAs (PolishSpace Unit)
  | N+1 => by
      have := orbitalPrefixPolishSpace N
      change PolishSpace (OrbitalPrefix N × Row (N+1))
      infer_instance

instance orbitalPrefixBorelSpace : (N : ℕ) → BorelSpace (OrbitalPrefix N)
  | 0 => inferInstanceAs (BorelSpace Unit)
  | N+1 => by
      have := orbitalPrefixBorelSpace N
      change BorelSpace (OrbitalPrefix N × Row (N+1))
      infer_instance

theorem continuous_prefixRows : ∀ N, Continuous (prefixRows N) := by
  intro N
  induction N with
  | zero => exact continuous_pi fun i => Fin.elim0 i
  | succ N ih =>
      apply continuous_pi
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [prefixRows, Fin.lastCases_last] using
          (continuous_snd : Continuous (Prod.snd : OrbitalPrefix (N+1) → Row (N+1)))
      · simpa only [prefixRows, Fin.lastCases_castSucc, Function.comp_def] using
          ((continuous_apply j).comp ih).comp
            (continuous_fst : Continuous (Prod.fst : OrbitalPrefix (N+1) → OrbitalPrefix N))

theorem continuous_rowsPrefix : ∀ N, Continuous (rowsPrefix N) := by
  intro N
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
      exact (ih.comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
        (continuous_apply (Fin.last N))

def orbitalPrefixHomeomorphRows (N : ℕ) :
    OrbitalPrefix N ≃ₜ ((i : Fin N) → Row (i.val+1)) where
  toEquiv := (orbitalPrefixEquivRows N).toEquiv
  continuous_toFun := continuous_prefixRows N
  continuous_invFun := continuous_rowsPrefix N

theorem continuous_prefixProjection (k N : ℕ) (hkN : k ≤ N) :
    Continuous (prefixProjection k N hkN) :=
  (continuous_rowsPrefix (k+1)).comp
    (continuous_pi fun i => (continuous_apply (Fin.castLE (Nat.succ_le_succ hkN) i)).comp
      (continuous_prefixRows (N+1)))

end OrbitalBeta.Foundations
