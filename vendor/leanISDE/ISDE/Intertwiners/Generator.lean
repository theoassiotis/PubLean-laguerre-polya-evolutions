import ISDE.Intertwiners.FellerKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! The generator limits and their transport through links in §2.5 of
arXiv:2408.00717v2. The operator arguments will be instantiated with the
(C_0) actions of the Feller kernels. -/

open Filter Set
open scoped NNReal Topology

namespace ISDE

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The right derivative in the Banach-space norm used in Definition 2.7. -/
def HasGeneratorValue (P : Time → V →L[ℝ] V) (f g : V) : Prop :=
  Tendsto (fun (t : Time) => (t : ℝ)⁻¹ • (P t f - f)) (𝓝[Ioi 0] 0) (𝓝 g)

theorem HasGeneratorValue.zero (P : Time → V →L[ℝ] V) :
    HasGeneratorValue P 0 0 := by
  simpa only [HasGeneratorValue, map_zero, sub_zero, smul_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : Time => (0 : V)) (𝓝[Ioi 0] 0) (𝓝 0))

theorem HasGeneratorValue.add {P : Time → V →L[ℝ] V} {f₁ f₂ g₁ g₂ : V}
    (h₁ : HasGeneratorValue P f₁ g₁) (h₂ : HasGeneratorValue P f₂ g₂) :
    HasGeneratorValue P (f₁ + f₂) (g₁ + g₂) := by
  unfold HasGeneratorValue at *
  convert h₁.add h₂ using 1
  ext t
  rw [map_add, add_sub_add_comm, smul_add]

theorem HasGeneratorValue.smul {P : Time → V →L[ℝ] V} {f g : V}
    (h : HasGeneratorValue P f g) (r : ℝ) : HasGeneratorValue P (r • f) (r • g) := by
  unfold HasGeneratorValue at *
  convert h.const_smul r using 1
  ext t
  rw [map_smul, ← smul_sub, smul_comm]

theorem HasGeneratorValue.unique {P : Time → V →L[ℝ] V} {f g h : V}
    (hg : HasGeneratorValue P f g) (hh : HasGeneratorValue P f h) : g = h :=
  tendsto_nhds_unique hg hh

/-- A bounded link intertwining the semigroups also intertwines the
generators, with membership in the target generator domain. -/
theorem HasGeneratorValue.intertwine {P : Time → V →L[ℝ] V} {Q : Time → W →L[ℝ] W}
    {f g : V} (h : HasGeneratorValue P f g) (J : V →L[ℝ] W)
    (hJ : ∀ t, (Q t).comp J = J.comp (P t)) :
    HasGeneratorValue Q (J f) (J g) := by
  unfold HasGeneratorValue at *
  have hcomm (t : Time) : Q t (J f) = J (P t f) :=
    DFunLike.congr_fun (hJ t) f
  have ht := (J.continuous.tendsto g).comp h
  simpa only [Function.comp_def, hcomm, ← map_sub, ← map_smul] using ht

/-- The graph of the right generator, as a linear relation. -/
def generatorGraph (P : Time → V →L[ℝ] V) : Submodule ℝ (V × V) where
  carrier := {v | HasGeneratorValue P v.1 v.2}
  zero_mem' := HasGeneratorValue.zero P
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

/-- The domain consists of the first coordinates of the generator graph. -/
def generatorDomain (P : Time → V →L[ℝ] V) : Submodule ℝ V :=
  (generatorGraph P).map (LinearMap.fst ℝ V V)

theorem mem_generatorDomain_iff {P : Time → V →L[ℝ] V} {f : V} :
    f ∈ generatorDomain P ↔ ∃ g, HasGeneratorValue P f g := by
  constructor
  · rintro ⟨⟨u,v⟩, hu, rfl⟩
    exact ⟨v, hu⟩
  · rintro ⟨g, hg⟩
    exact ⟨(f,g), hg, rfl⟩

/-- Definition 2.8 requires domain inclusion and graph density. -/
def IsGeneratorCore (P : Time → V →L[ℝ] V) (C : Submodule ℝ V) : Prop :=
  C ≤ generatorDomain P ∧ closure ({v | v.1 ∈ C} ∩ (generatorGraph P : Set (V × V))) =
    (generatorGraph P : Set (V × V))

/-- A core supplies graph approximations at every positive precision. -/
theorem IsGeneratorCore.exists_near {P : Time → V →L[ℝ] V} {C : Submodule ℝ V}
    (hC : IsGeneratorCore P C) {f g : V} (h : HasGeneratorValue P f g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ C, ∃ v, HasGeneratorValue P u v ∧ ‖u - f‖ < ε ∧ ‖v - g‖ < ε := by
  have hmem : (f, g) ∈ closure ({v | v.1 ∈ C} ∩ (generatorGraph P : Set (V × V))) := by
    rw [hC.2]
    exact h
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  exact ⟨u, hu, v, hv, hdist.1, hdist.2⟩

/-- Generator approximation through the embeddings of Definition 2.27.
Each finite approximant belongs to the indicated finite core. -/
def ApproximatesGeneratorGraph {U : ℕ → Type*}
    [∀ n, NormedAddCommGroup (U n)] [∀ n, NormedSpace ℝ (U n)]
    (R : ∀ n, Time → U n →L[ℝ] U n) (C : ∀ n, Submodule ℝ (U n))
    (π : ∀ n, W →L[ℝ] U n) (f g : W) : Prop :=
  ∃ (fn gn : ∀ n, U n), (∀ n, fn n ∈ C n) ∧
    (∀ n, HasGeneratorValue (R n) (fn n) (gn n)) ∧
    Tendsto (fun n => ‖fn n - π n f‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖gn n - π n g‖) atTop (𝓝 0)

section Approximation

variable {U : ℕ → Type*} [∀ n, NormedAddCommGroup (U n)] [∀ n, NormedSpace ℝ (U n)]
variable {R : ∀ n, Time → U n →L[ℝ] U n} {C : ∀ n, Submodule ℝ (U n)}
variable {π : ∀ n, W →L[ℝ] U n}

theorem ApproximatesGeneratorGraph.zero (R : ∀ n, Time → U n →L[ℝ] U n)
    (C : ∀ n, Submodule ℝ (U n)) (π : ∀ n, W →L[ℝ] U n) :
    ApproximatesGeneratorGraph R C π 0 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun n => (C n).zero_mem, fun n => HasGeneratorValue.zero (R n), ?_, ?_⟩ <;>
    simpa only [map_zero, sub_zero, norm_zero] using tendsto_const_nhds

theorem ApproximatesGeneratorGraph.add {f₁ g₁ f₂ g₂ : W}
    (h₁ : ApproximatesGeneratorGraph R C π f₁ g₁) (h₂ : ApproximatesGeneratorGraph R C π f₂ g₂) :
    ApproximatesGeneratorGraph R C π (f₁+f₂) (g₁+g₂) := by
  obtain ⟨u₁, v₁, hC₁, hL₁, hu₁, hv₁⟩ := h₁
  obtain ⟨u₂, v₂, hC₂, hL₂, hu₂, hv₂⟩ := h₂
  refine ⟨fun n => u₁ n+u₂ n, fun n => v₁ n+v₂ n, fun n => (C n).add_mem (hC₁ n) (hC₂ n),
    fun n => (hL₁ n).add (hL₂ n), ?_, ?_⟩
  · have he := hu₁.add hu₂
    rw [zero_add] at he
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
    rw [map_add, add_sub_add_comm]
    exact norm_add_le _ _
  · have he := hv₁.add hv₂
    rw [zero_add] at he
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
    rw [map_add, add_sub_add_comm]
    exact norm_add_le _ _

theorem ApproximatesGeneratorGraph.smul {f g : W}
    (h : ApproximatesGeneratorGraph R C π f g) (r : ℝ) :
    ApproximatesGeneratorGraph R C π (r • f) (r • g) := by
  obtain ⟨u, v, hC, hL, hu, hv⟩ := h
  refine ⟨fun n => r • u n, fun n => r • v n, fun n => (C n).smul_mem r (hC n),
    fun n => (hL n).smul r, ?_, ?_⟩
  · simpa only [map_smul, ← smul_sub, norm_smul, mul_zero] using hu.const_mul ‖r‖
  · simpa only [map_smul, ← smul_sub, norm_smul, mul_zero] using hv.const_mul ‖r‖

end Approximation

/-- In the setting of Corollary 2.29, approximate a linked graph element by
members of the finite cores with an additional error of at most (1/(n+1)). -/
theorem approximatesGeneratorGraph_of_domain {U : ℕ → Type*}
    [∀ n, NormedAddCommGroup (U n)] [∀ n, NormedSpace ℝ (U n)]
    {R : ∀ n, Time → U n →L[ℝ] U n} {C : ∀ n, Submodule ℝ (U n)}
    {π : ∀ n, W →L[ℝ] U n} {f g : W} (hC : ∀ n, IsGeneratorCore (R n) (C n))
    (fn gn : ∀ n, U n) (hgraph : ∀ n, HasGeneratorValue (R n) (fn n) (gn n))
    (hfun : Tendsto (fun n => ‖fn n - π n f‖) atTop (𝓝 0))
    (hgen : Tendsto (fun n => ‖gn n - π n g‖) atTop (𝓝 0)) :
    ApproximatesGeneratorGraph R C π f g := by
  have hnear (n : ℕ) :=
    (hC n).exists_near (hgraph n) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose un hu vn hgraph' hf' hg' using hnear
  refine ⟨un, vn, hu, hgraph', ?_, ?_⟩
  · have hErr := tendsto_one_div_add_atTop_nhds_zero_nat.add hfun
    rw [zero_add] at hErr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hErr
    exact (by simpa only [dist_eq_norm] using dist_triangle (un n) (fn n) (π n f) :
      ‖un n - π n f‖ ≤ ‖un n - fn n‖ + ‖fn n - π n f‖).trans
      (add_le_add_left (hf' n).le _)
  · have hErr := tendsto_one_div_add_atTop_nhds_zero_nat.add hgen
    rw [zero_add] at hErr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hErr
    exact (by simpa only [dist_eq_norm] using dist_triangle (vn n) (gn n) (π n g) :
      ‖vn n - π n g‖ ≤ ‖vn n - gn n‖ + ‖gn n - π n g‖).trans
      (add_le_add_left (hg' n).le _)

/-- The operator calculation of Proposition 2.28 for one linked test on the
boundary core. The two uniform estimates are those for (g) and (L_Kg)
in Corollary 2.25. -/
theorem linked_generator_approximation
    {U : ℕ → Type*} [∀ n, NormedAddCommGroup (U n)] [∀ n, NormedSpace ℝ (U n)]
    (P : Time → V →L[ℝ] V) (Q : Time → W →L[ℝ] W)
    (R : ∀ n, Time → U n →L[ℝ] U n)
    (J : V →L[ℝ] W) (Jn : ∀ n, V →L[ℝ] U n) (π : ∀ n, W →L[ℝ] U n)
    {f g : V} (hf : HasGeneratorValue P f g)
    (hJ : ∀ t, (Q t).comp J = J.comp (P t))
    (hJn : ∀ n t, (R n t).comp (Jn n) = (Jn n).comp (P t))
    (hfun : Tendsto (fun n => ‖Jn n f - π n (J f)‖) atTop (𝓝 0))
    (hgen : Tendsto (fun n => ‖Jn n g - π n (J g)‖) atTop (𝓝 0)) :
    HasGeneratorValue Q (J f) (J g) ∧
      ∃ (fn gn : ∀ n, U n),
        (∀ n, HasGeneratorValue (R n) (fn n) (gn n)) ∧
        Tendsto (fun n => ‖fn n - π n (J f)‖) atTop (𝓝 0) ∧
        Tendsto (fun n => ‖gn n - π n (J g)‖) atTop (𝓝 0) :=
  ⟨hf.intertwine J hJ, fun n => Jn n f, fun n => Jn n g,
    fun n => hf.intertwine (Jn n) (hJn n), hfun, hgen⟩

end ISDE
