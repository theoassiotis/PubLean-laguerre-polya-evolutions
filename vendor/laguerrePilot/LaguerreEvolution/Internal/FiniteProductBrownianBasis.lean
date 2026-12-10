module

public import LaguerreEvolution.Internal.JacobiSourceTransitionFamily
public import Mathlib.Probability.Independence.Basic

/-! Finite independent products preserve Brownian laws and provide the full joint
natural filtration, including independence of paired future increments. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace LaguerreGeneral.Internal.FiniteProductBrownianBasis

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independent pairs on each factor yield independent vectors on the product. -/
lemma indepFun_pi_vectors (n : ℕ) {X : Ω → E} {Y : Ω → F}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P) :
    IndepFun (fun ω : Fin n → Ω => fun i => X (ω i))
      (fun ω : Fin n → Ω => fun i => Y (ω i)) (Measure.pi fun _ => P) := by
  have hx : Measurable (fun ω : Fin n → Ω => fun i => X (ω i)) :=
    Measurable.of_eval fun i => hX.comp (measurable_pi_apply i)
  have hy : Measurable (fun ω : Fin n → Ω => fun i => Y (ω i)) :=
    Measurable.of_eval fun i => hY.comp (measurable_pi_apply i)
  apply (indepFun_iff_map_prod_eq_prod_map_map
    hx.aemeasurable hy.aemeasurable).2
  rw [Measure.pi_map_pi (fun _ => hX.aemeasurable),
    Measure.pi_map_pi (fun _ => hY.aemeasurable)]
  calc
    _ = ((Measure.pi fun _ : Fin n => P).map
        (fun ω i => (X (ω i), Y (ω i)))).map
          (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin n)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (Measure.pi fun _ : Fin n => (P.map X).prod (P.map Y)).map
          (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin n)) := by
      rw [Measure.pi_map_pi (fun _ => (hX.prodMk hY).aemeasurable),
        hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = _ := (measurePreserving_arrowProdEquivProdArrow E F (Fin n)
      (fun _ => P.map X) (fun _ => P.map Y)).map_eq

variable {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Pulling back along a measure preserving map preserves the exact Brownian contract. -/
lemma brownian_comp_measurePreserving {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Measure Ξ} {f : Ξ → Ω} (hf : MeasurePreserving f Q P)
    (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t ω => B t (f ω)) Q where
  hasLaw I := (hB.hasLaw I).comp hf.hasLaw
  cont := hf.quasiMeasurePreserving.ae hB.cont

/-- The finite vector process of independent copies of a scalar process. -/
def process (n : ℕ) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → (Fin n → Ω) → Fin n → ℝ :=
  fun t ω i => B t (ω i)

lemma measurable_process (n : ℕ) (hB : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    Measurable (process n B t) := by
  exact Measurable.of_eval fun i => (hB t).comp (measurable_pi_apply i)

/-- The natural filtration of the complete vector of coordinate Brownian motions. -/
def filtration (n : ℕ) (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin n → Ω)) :=
  Filtration.natural (process n B) fun t => (measurable_process n hB t).stronglyMeasurable

lemma adapted (n : ℕ) (hB : ∀ t, Measurable (B t)) (i : Fin n) :
    StronglyAdapted (filtration n B hB) (fun t ω => B t (ω i)) := by
  intro t
  exact (continuous_apply i).comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural
      (fun t => (measurable_process n hB t).stronglyMeasurable) t)

/-- The whole vector of increments is independent of every coordinate's whole past. -/
lemma increments_indep_past (n : ℕ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (fun ω : Fin n → Ω => fun i => B t (ω i) - B s (ω i))
      (fun ω : Fin n → Ω => fun u : Iic s => fun i => B u (ω i))
      (Measure.pi fun _ => P) := by
  have hscalar : IndepFun (fun ω => B t ω - B s ω)
      (fun ω (u : Iic s) => B u ω) P := by
    have h := (hB.toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_apply (t-s)) measurable_id
    simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using h
  have h := indepFun_pi_vectors n ((hm t).sub (hm s))
    (Measurable.of_eval fun _ => hm _) hscalar
  exact h.comp (φ := id) (ψ := fun x : Fin n → Iic s → ℝ => fun u i => x i u)
    measurable_id (by fun_prop)

/-- The whole vector future is independent of the full natural past σ-algebra. -/
lemma increments_independent (n : ℕ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω : Fin n → Ω => fun i => B t (ω i) - B s (ω i)) inferInstance)
      (filtration n B hm s) (Measure.pi fun _ => P) := by
  rw [filtration, Filtration.natural_eq_comap]
  exact increments_indep_past n hB hm s t hst

/-- Assemble every exact source-basis field from one measurable scalar Brownian motion. -/
noncomputable def basis (n : ℕ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) :
    JacobiSourceBrownianBasis n (Fin n → Ω) (Measure.pi fun _ => P) where
  B i t ω := B t (ω i)
  brownian i := brownian_comp_measurePreserving (measurePreserving_eval (fun _ => P) i) hB
  filtration := filtration n B hm
  adapted := adapted n hm
  independent i s t hst := by
    have h := (increments_indep_past n hB hm s t hst).comp
      (measurable_pi_apply i) measurable_id
    rw [filtration, Filtration.natural_eq_comap]
    exact h
  cross i j hij s t _ :=
    (iIndepFun_pi (fun _ : Fin n => ((hm t).sub (hm s)).aemeasurable)).indepFun hij
  joint i j _ s t hst := by
    have h := (increments_indep_past n hB hm s t hst).comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) measurable_id
    rw [filtration, Filtration.natural_eq_comap]
    exact h

end LaguerreGeneral.Internal.FiniteProductBrownianBasis
