module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
import Mathlib.Data.Finset.Max
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.MeasureTheory.Constructions.Projective

/-! Whole future-path independence on the supplied Brownian filtration. -/

@[expose] public section
noncomputable section

open Set MeasureTheory MeasurableSpace ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private theorem indep_sup_of_indep_sup
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c : MeasurableSpace Ω} (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (hac : Indep a c P) (hb_ac : Indep b (a ⊔ c) P) :
    Indep (a ⊔ b) c P := by
  let D : Set (Set Ω) := {s | ∃ u v, MeasurableSet[a] u ∧ MeasurableSet[b] v ∧ s = u ∩ v}
  have hDa : a ≤ generateFrom D := by
    intro s hs
    exact measurableSet_generateFrom ⟨s, univ, hs, MeasurableSet.univ, (inter_univ s).symm⟩
  have hDb : b ≤ generateFrom D := by
    intro s hs
    exact measurableSet_generateFrom ⟨univ, s, MeasurableSet.univ, hs, (univ_inter s).symm⟩
  have hD : a ⊔ b = generateFrom D := by
    refine le_antisymm (sup_le hDa hDb) (generateFrom_le ?_)
    rintro s ⟨u, v, hu, hv, rfl⟩
    exact ((le_sup_left : a ≤ a ⊔ b) _ hu).inter ((le_sup_right : b ≤ a ⊔ b) _ hv)
  have hPi : IsPiSystem D := by
    rintro s ⟨u, v, hu, hv, rfl⟩ t ⟨w, z, hw, hz, rfl⟩ _
    refine ⟨u ∩ w, v ∩ z, hu.inter hw, hv.inter hz, ?_⟩
    ext x
    simp only [mem_inter_iff]
    tauto
  refine IndepSets.indep (sup_le ha hb) hc hPi (@isPiSystem_measurableSet Ω c)
    hD (@generateFrom_measurableSet Ω c).symm ?_
  simp only [IndepSets, Kernel.IndepSets, ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
  rintro s t ⟨u, v, hu, hv, rfl⟩ ht
  have huct : MeasurableSet[a ⊔ c] (u ∩ t) :=
    ((le_sup_left : a ≤ a ⊔ c) _ hu).inter ((le_sup_right : c ≤ a ⊔ c) _ ht)
  have he : (u ∩ v) ∩ t = v ∩ (u ∩ t) := by
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [he, (hb_ac.indepSet_of_measurableSet hv huct).measure_inter_eq_mul,
    (hac.indepSet_of_measurableSet hu ht).measure_inter_eq_mul, inter_comm u v,
    (hb_ac.indepSet_of_measurableSet hv ((le_sup_left : a ≤ a ⊔ c) _ hu)).measure_inter_eq_mul,
    mul_assoc]

/-- The Brownian future, recentered at the starting time. -/
def brownianFuture {Ω E : Type*} [Sub E] (B : ℝ≥0 → Ω → E)
    (r : Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) : E :=
  B (r ω + t) ω - B (r ω) ω

/-- If each Brownian increment is independent of the supplied earlier
filtration, then the entire recentered future path is independent of its
supplied past at every deterministic time. -/
theorem brownianFuture_indep_const_of_adapted
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → E}
    (hBa : Adapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (brownianFuture B (fun _ => s)) inferInstance) (ℱ s) P := by
  classical
  let V : ℝ≥0 → Ω → E := fun t ω => B (s + t) ω - B s ω
  let M : ℝ≥0 → MeasurableSpace Ω := fun t => MeasurableSpace.comap (V t) inferInstance
  have hM (t : ℝ≥0) : M t ≤ ℱ (s + t) := by
    apply measurable_iff_comap_le.mp
    exact (hBa (s + t)).sub
      ((hBa s).mono (ℱ.mono (by simp)) le_rfl)
  let S : Finset ℝ≥0 → MeasurableSpace Ω := fun I => ⨆ t ∈ I, M t
  have hS (I : Finset ℝ≥0) : S I ≤ m :=
    iSup₂_le fun t _ => (hM t).trans (ℱ.le _)
  have hIndep (I : Finset ℝ≥0) : Indep (S I) (ℱ s) P := by
    induction I using Finset.induction_on_max with
    | empty => simpa [S] using (indep_bot_left (μ := P) (ℱ s))
    | insert t I hLt ih =>
      have hinsert : S (insert t I) = M t ⊔ S I := Finset.iSup_insert t I M
      rw [hinsert]
      by_cases hn : I.Nonempty
      · let u := I.max' hn
        have hu : u ∈ I := Finset.max'_mem I hn
        have hut : u ≤ t := (hLt u hu).le
        let D : Ω → E := fun ω => B (s + t) ω - B (s + u) ω
        have hSa : S I ≤ ℱ (s + u) :=
          iSup₂_le fun v hv => (hM v).trans (ℱ.mono (by gcongr; exact Finset.le_max' I v hv))
        have hs : ℱ s ≤ ℱ (s + u) := ℱ.mono (by simp)
        have hDm : MeasurableSpace.comap D inferInstance ≤ m := by
          apply measurable_iff_comap_le.mp
          exact ((hBa (s + t)).mono (ℱ.le _) le_rfl).sub
            ((hBa (s + u)).mono (ℱ.le _) le_rfl)
        have hd : Indep (MeasurableSpace.comap D inferInstance) (S I ⊔ ℱ s) P :=
          indep_of_indep_of_le_right (hind (s + u) (s + t) (by gcongr)) (sup_le hSa hs)
        have hj := indep_sup_of_indep_sup (hS I) hDm (ℱ.le s) ih hd
        refine indep_of_indep_of_le_left hj (sup_le ?_ le_sup_left)
        have hVu : Measurable[S I ⊔ MeasurableSpace.comap D inferInstance] (V u) :=
          (measurable_iff_comap_le.mpr (le_iSup₂_of_le u hu (le_rfl : M u ≤ M u))).mono
            le_sup_left le_rfl
        have hD : Measurable[S I ⊔ MeasurableSpace.comap D inferInstance] D :=
          (measurable_iff_comap_le.mpr (le_sup_right : MeasurableSpace.comap D inferInstance ≤ _))
        apply measurable_iff_comap_le.mp
        convert hD.add hVu using 1
        ext ω
        dsimp [V, D]
        exact (sub_add_sub_cancel _ _ _).symm
      · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        simpa [he, S, M, V] using hind s (s + t) (by simp)
  have hSmono : Monotone S := fun I J hIJ =>
    iSup₂_le fun t ht => le_iSup₂_of_le t (hIJ ht) le_rfl
  have hAll : Indep (⨆ I, S I) (ℱ s) P :=
    indep_iSup_of_monotone hIndep hS (ℱ.le s) hSmono
  refine indep_of_indep_of_le_left hAll ?_
  change (MeasurableSpace.pi.comap (fun ω t => V t ω)) ≤ _
  simp only [MeasurableSpace.pi, comap_iSup, comap_comp, Function.comp_def]
  exact iSup_le fun t => le_iSup_of_le ({t} : Finset ℝ≥0) (le_iSup₂_of_le t (by simp) le_rfl)

/-- Deterministic whole future-path independence for the scalar Brownian inputs. -/
theorem brownianFuture_indep_const
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (brownianFuture B (fun _ => s)) inferInstance) (ℱ s) P :=
  brownianFuture_indep_const_of_adapted hBa.adapted hind s

/-- A deterministic future has the same raw path law as the original
Brownian motion. The comparison is on the product sigma algebra. -/
theorem brownianFuture_identDistrib_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    IdentDistrib (brownianFuture B (fun _ => s)) (fun ω t => B t ω) P P := by
  let X := fun t ω => brownianFuture B (fun _ => s) ω t
  have hX : IsBrownianReal X P := hB.shift s
  have hmX : Measurable (fun ω t => X t ω) :=
    Measurable.of_eval fun t => (hBm (s + t)).sub (hBm s)
  have hmB : Measurable (fun ω t => B t ω) :=
    Measurable.of_eval hBm
  refine ⟨hmX.aemeasurable, hmB.aemeasurable, ?_⟩
  have hXP : IsProjectiveLimit (P.map (fun ω t => X t ω))
      BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (by fun_prop) hmX]
    exact (hX.hasLaw I).map_eq
  have hBP : IsProjectiveLimit (P.map (fun ω t => B t ω))
      BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (by fun_prop) hmB]
    exact (hB.hasLaw I).map_eq
  exact hXP.unique hBP

end InterlacingDiffusions.Stochastic
