module

public import GLNSpde.Finite.ZeroTailReduction
public import GLNSpde.Finite.LogBrownianIto
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Product enlargement of a supplied Brownian probability space by an
independent constructed Brownian family. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators NNReal ENNReal

namespace GLNSpde

open Draft

/-- Independence of two sigma-algebras on each factor gives independence
of their products on the actual product probability space. -/
theorem indep_product_spaces {Ω Ξ : Type} {a b : MeasurableSpace Ω} {c d : MeasurableSpace Ξ}
    {mΩ : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ}
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : a ≤ mΩ) (hb : b ≤ mΩ) (hc : c ≤ mΞ) (hd : d ≤ mΞ)
    (h₁ : Indep a b P) (h₂ : Indep c d Q) :
    Indep (a.prod c) (b.prod d) (P.prod Q) := by
  have hac : a.prod c ≤ mΩ.prod mΞ :=
    sup_le ((MeasurableSpace.comap_mono ha).trans le_sup_left)
      ((MeasurableSpace.comap_mono hc).trans le_sup_right)
  have hbd : b.prod d ≤ mΩ.prod mΞ :=
    sup_le ((MeasurableSpace.comap_mono hb).trans le_sup_left)
      ((MeasurableSpace.comap_mono hd).trans le_sup_right)
  refine IndepSets.indep hac hbd (@isPiSystem_prod Ω Ξ a c) (@isPiSystem_prod Ω Ξ b d)
    (@generateFrom_prod Ω Ξ a c).symm (@generateFrom_prod Ω Ξ b d).symm ?_
  simp only [IndepSets, Kernel.IndepSets, ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
  rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨w, hw, z, hz, rfl⟩
  change (P.prod Q) ((u ×ˢ v) ∩ (w ×ˢ z)) = (P.prod Q) (u ×ˢ v) * (P.prod Q) (w ×ˢ z)
  rw [prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (h₁.indepSet_of_measurableSet hu hw).measure_inter_eq_mul,
    (h₂.indepSet_of_measurableSet hv hz).measure_inter_eq_mul]
  ac_rfl

/-- The product of the original and added filtrations, on the actual
product sample space. -/
def glProductFiltration {Ω Ξ : Type} {mΩ : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ}
    (F : Filtration Time mΩ) (G : Filtration Time mΞ) :
    Filtration Time (mΩ.prod mΞ) where
  seq t := (F t).prod (G t)
  mono' _ _ h := sup_le ((MeasurableSpace.comap_mono (F.mono h)).trans le_sup_left)
    ((MeasurableSpace.comap_mono (G.mono h)).trans le_sup_right)
  le' t := sup_le ((MeasurableSpace.comap_mono (F.le t)).trans le_sup_left)
    ((MeasurableSpace.comap_mono (G.le t)).trans le_sup_right)

/-- Joining finite independent families on separate sample factors keeps
full independence of the concatenated coordinate family. -/
theorem iIndepFun_sum_on_product {Ω Ξ I J E : Type} [Fintype I] [Fintype J]
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : I → Ω → E) (Y : J → Ξ → E) (hX : ∀ i, Measurable (X i))
    (hY : ∀ j, Measurable (Y j)) (hiX : iIndepFun X P) (hiY : iIndepFun Y Q) :
    iIndepFun (fun k : I ⊕ J => Sum.elim (fun i (ω : Ω × Ξ) => X i ω.1)
      (fun j ω => Y j ω.2) k) (P.prod Q) := by
  let Z : I ⊕ J → Ω × Ξ → E := Sum.elim (fun i ω => X i ω.1) (fun j ω => Y j ω.2)
  have hZ (k : I ⊕ J) : Measurable (Z k) := by
    cases k with
    | inl i => exact (hX i).comp measurable_fst
    | inr j => exact (hY j).comp measurable_snd
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hZ k).aemeasurable)).mpr
  let ν : I ⊕ J → Measure E := Sum.elim (fun i => P.map (X i)) (fun j => Q.map (Y j))
  have (k : I ⊕ J) : IsProbabilityMeasure (ν k) := by
    cases k with
    | inl i => exact (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
    | inr j => exact (Measure.isProbabilityMeasure_map_iff (hY j).aemeasurable).mpr inferInstance
  have hcoord (k : I ⊕ J) : (P.prod Q).map (Z k) = ν k := by
    cases k with
    | inl i =>
      rw [show Z (.inl i) = X i ∘ Prod.fst from rfl, ← Measure.map_map (hX i) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
      rfl
    | inr j =>
      rw [show Z (.inr j) = Y j ∘ Prod.snd from rfl, ← Measure.map_map (hY j) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      rfl
  rw [show (fun k => (P.prod Q).map (Z k)) = ν from funext hcoord]
  have hmap := (measurePreserving_sumPiEquivProdPi_symm ν).map_eq
  rw [show (Measure.pi (fun i : I => ν (.inl i))) = P.map (fun ω i => X i ω) from
    (hiX.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).symm,
    show (Measure.pi (fun j : J => ν (.inr j))) = Q.map (fun ω j => Y j ω) from
    (hiY.map_fun_eq_pi_map (fun j => (hY j).aemeasurable)).symm,
    Measure.map_prod_map P Q (Measurable.of_eval hX) (Measurable.of_eval hY),
    Measure.map_map (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => E)).symm.measurable
      ((Measurable.of_eval hX).prodMap (Measurable.of_eval hY))] at hmap
  convert hmap using 2
  funext ω k
  cases k <;> rfl

/-- The two original Brownian families coexist on their product basis,
with the product filtration and all joint future independence. -/
theorem isBrownianFamily_sum_on_product {Ω Ξ I J : Type} [Fintype I] [Fintype J]
    {mΩ : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ}
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration Time mΩ} {G : Filtration Time mΞ}
    {B : I → Ω → Path ℝ} {C : J → Ξ → Path ℝ}
    (hB : isBrownianFamily P F B) (hC : isBrownianFamily Q G C) :
    isBrownianFamily (P.prod Q) (glProductFiltration F G)
      (Sum.elim (fun i (ω : Ω × Ξ) => B i ω.1) (fun j ω => C j ω.2)) := by
  let A : I ⊕ J → Ω × Ξ → Path ℝ :=
    Sum.elim (fun i ω => B i ω.1) (fun j ω => C j ω.2)
  refine ⟨?_, iIndepFun_sum_on_product B C hB.1 hC.1 hB.2.1 hC.2.1, ?_, ?_, ?_⟩
  · intro k
    cases k with
    | inl i => exact (hB.1 i).comp measurable_fst
    | inr j => exact (hC.1 j).comp measurable_snd
  · intro k
    cases k with
    | inl i =>
      have hp : MeasurePreserving (Prod.fst : Ω × Ξ → Ω) (P.prod Q) P := measurePreserving_fst
      refine ⟨⟨fun S => ((hB.2.2.1 i).hasLaw S).comp hp.hasLaw⟩,
        hp.quasiMeasurePreserving.ae (hB.2.2.1 i).cont⟩
    | inr j =>
      have hp : MeasurePreserving (Prod.snd : Ω × Ξ → Ξ) (P.prod Q) Q := measurePreserving_snd
      refine ⟨⟨fun S => ((hC.2.2.1 j).hasLaw S).comp hp.hasLaw⟩,
        hp.quasiMeasurePreserving.ae (hC.2.2.1 j).cont⟩
  · intro k t
    cases k with
    | inl i => exact (hB.2.2.2.1 i t).comp (@measurable_fst Ω Ξ (F t) (G t))
    | inr j => exact (hC.2.2.2.1 j t).comp (@measurable_snd Ω Ξ (F t) (G t))
  · intro s
    let a : MeasurableSpace Ω := ⨆ i : I, ⨆ u : Time,
      MeasurableSpace.comap (fun ω => B i ω (s + u) - B i ω s) (borel ℝ)
    let c : MeasurableSpace Ξ := ⨆ j : J, ⨆ u : Time,
      MeasurableSpace.comap (fun ω => C j ω (s + u) - C j ω s) (borel ℝ)
    have ha : a ≤ mΩ := iSup_le fun i => iSup_le fun u =>
      (((ContinuousMap.measurable_eval (s + u)).comp (hB.1 i)).sub
        ((ContinuousMap.measurable_eval s).comp (hB.1 i))).comap_le
    have hc : c ≤ mΞ := iSup_le fun j => iSup_le fun u =>
      (((ContinuousMap.measurable_eval (s + u)).comp (hC.1 j)).sub
        ((ContinuousMap.measurable_eval s).comp (hC.1 j))).comap_le
    apply indep_of_indep_of_le_left
      (indep_product_spaces ha (F.le s) hc (G.le s) (hB.2.2.2.2 s) (hC.2.2.2.2 s))
    apply iSup_le
    intro k
    apply iSup_le
    intro u
    cases k with
    | inl i =>
      have hEval : Measurable[a] (fun ω => B i ω (s + u) - B i ω s) :=
        measurable_iff_comap_le.mpr (le_iSup_of_le i (le_iSup
          (fun v : Time => MeasurableSpace.comap (fun ω => B i ω (s + v) - B i ω s) (borel ℝ)) u))
      exact (hEval.comp (@measurable_fst Ω Ξ a c)).comap_le
    | inr j =>
      have hEval : Measurable[c] (fun ω => C j ω (s + u) - C j ω s) :=
        measurable_iff_comap_le.mpr (le_iSup_of_le j (le_iSup
          (fun v : Time => MeasurableSpace.comap (fun ω => C j ω (s + v) - C j ω s) (borel ℝ)) u))
      exact (hEval.comp (@measurable_snd Ω Ξ a c)).comap_le

/-- Convergence in measure is preserved by adding an independent sample
factor. This holds even for an initially unmeasurable residual function. -/
theorem tendstoInMeasure_fst_product {Ω Ξ E : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [EDist E] {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {f : ℕ → Ω → E} {g : Ω → E} (h : TendstoInMeasure P f atTop g) :
    TendstoInMeasure (P.prod Q) (fun m (ω : Ω × Ξ) => f m ω.1) atTop (fun ω => g ω.1) := by
  intro ε hε
  have he (m : ℕ) : {ω : Ω × Ξ | ε ≤ edist (f m ω.1) (g ω.1)} =
      {ω : Ω | ε ≤ edist (f m ω) (g ω)} ×ˢ univ := by
    ext ω
    simp
  simpa only [he, Measure.prod_prod, measure_univ, mul_one] using h ε hε

end GLNSpde
