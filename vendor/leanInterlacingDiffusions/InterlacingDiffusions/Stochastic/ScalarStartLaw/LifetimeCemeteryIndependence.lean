module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelFactor
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CountableRestartMixture

/-! The physical lifetime-killed coordinate path after sending each
trajectory to a cemetery state is determined by its own Brownian input. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- On raw real paths this is a measurable adapter. On continuous real
paths its cutoff is precisely the original strict compact clock. -/
def compactCemeteryPath (l u : ℝ) (T : ℝ≥0) (w : RealPath) (t : ℝ≥0) : EReal :=
  if t < pathExit l u T w then (w t : EReal) else ⊤

theorem measurable_compactCemeteryPath (l u : ℝ) (T : ℝ≥0) :
    Measurable (compactCemeteryPath l u T) := by
  apply Measurable.of_eval
  intro t
  exact (measurable_coe_real_ereal.comp (measurable_pi_apply t)).ite
    (measurableSet_lt (α:=ℝ≥0) measurable_const (pathExit_measurable l u T)) measurable_const

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

/-- Any actual compact prefix under (R), stopped at its first exit, is a
measurable function of its own Brownian driver, up to a common null event. -/
theorem exists_measurable_compactCemetery_path_map
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    {A l x u U : ℝ} (hAl : A < l) (hlx : l < x) (hxu : x < u) (huU : u < U)
    (hI : Icc A U ⊆ I) {T : ℝ≥0} (hT : 0 < T)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ)) :
    ∃ F : RealPath → ℝ≥0 → EReal, Measurable F ∧
      ∀ᵐ ω ∂P, ∀ t, F (fun v => B v ω) t =
        if t < scalarInteriorExit S.path l u T ω then (S.path t ω : EReal) else ⊤ := by
  have hx : x ∈ I := hI ⟨(hAl.trans hlx).le,(hxu.trans huU).le⟩
  obtain ⟨M⟩ := exists_regular_scale_model R A U x (hAl.trans (hlx.trans (hxu.trans huU))) hI hx
  let Z := (exists_global_scalar_bounded hB ℱ hBa hind hnull M.noise M.L M.D M.lip M.bound
    (scalarScalePrimitive a b x 1 x)).some
  obtain ⟨S₀,hS₀,_,D,hD⟩ := M.toStoppedAtAnchor R A l x u U x hx hAl hlx hxu huU hI T hT Z
  obtain ⟨G,hG,hEq⟩ := exists_measurable_global_scalar_path_map M.lip M.bound Z
  let UPath (w : RealPath) : RealPath := fun t => M.inverse (G w t)
  have hUm : Measurable UPath := Measurable.of_eval (fun t =>
    M.smooth.continuous.measurable.comp ((measurable_pi_apply t).comp hG))
  have hJ := ScalarStoppedPrefixSDE.pathwise_unique_of_regular hB ℱ hBa hind R hlx hxu
    ((Icc_subset_Icc hAl.le huU.le).trans hI) hT S S₀ C D hC hD
  refine ⟨compactCemeteryPath l u T ∘ UPath, (measurable_compactCemeteryPath l u T).comp hUm, ?_⟩
  filter_upwards [hEq,hJ] with ω hEq hJ t
  have he : UPath (fun v => B v ω) = fun v => S₀.path v ω := by
    funext v
    change M.inverse (G (fun u => B u ω) v) = S₀.path v ω
    rw [← hEq v, hS₀]
  change compactCemeteryPath l u T (UPath (fun v => B v ω)) t = _
  rw [he,compactCemeteryPath,pathExit_eq l u T _ (S₀.continuous_path ω)]
  change (if t < scalarInteriorExit S₀.path l u T ω then (S₀.path t ω : EReal) else ⊤) = _
  rw [← hJ.1]
  by_cases ht : t < scalarInteriorExit S.path l u T ω
  · rw [ite_eq_left ht, ite_eq_left ht, hJ.2 t ht.le]
  · rw [ite_eq_right ht, ite_eq_right ht]

private theorem measurable_first_nonCemetery {D : Type*} [MeasurableSpace D]
    (F : ℕ → D → EReal) (hF : ∀ n, Measurable (F n)) :
    ∃ G : D → EReal, Measurable G ∧ ∀ z,
      ((∀ n, F n z = ⊤) → G z = ⊤) ∧
      ((∃ n, F n z ≠ ⊤) → ∃ n, F n z ≠ ⊤ ∧ G z = F n z) := by
  classical
  let S n : Set D := {z | F n z ≠ ⊤}
  let A := ⋃ n, S n
  have hS (n) : MeasurableSet (S n) := ((hF n) (measurableSet_singleton ⊤)).compl
  have hA : MeasurableSet A := MeasurableSet.iUnion hS
  have he (z : D) : ∃ n, z ∈ S n ∨ z ∉ A := by
    by_cases hz : z ∈ A
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr hz⟩
  let j := fun z => Nat.find (he z)
  have hj : Measurable j := measurable_find he (fun n => (hS n).union hA.compl)
  refine ⟨fun z => F (j z) z, measurable_countable_select hj hF, fun z => ⟨?_,?_⟩⟩
  · intro h
    exact h _
  · rintro ⟨n,hn⟩
    have hz : z ∈ A := mem_iUnion.mpr ⟨n,hn⟩
    exact ⟨j z, (Nat.find_spec (he z)).resolve_right (not_not_intro hz), rfl⟩

/-- Literal killing at the actual maximal interior lifetime, with the
distinguished value `⊤` only as cemetery. -/
def lifetimeCemeteryPath {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E) (ω : Ω) (t : ℝ≥0) : EReal :=
  if (t : WithTop ℝ≥0) < F.lifetime ω then (F.path t ω : EReal) else ⊤

/-- The entire actual cemetery path is determined by the one Brownian
driver on a single full-measure event, over all times. -/
theorem exists_measurable_lifetimeCemetery_path_map
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E) :
    ∃ G : RealPath → ℝ≥0 → EReal, Measurable G ∧
      (fun ω => G (fun v => B v ω)) =ᵐ[P] lifetimeCemeteryPath F := by
  have hW (n : ℕ) := E.outer_margin R.isOpen R.ordConnected n
  choose A U hA hU hI using hW
  have hc (n : ℕ) := exists_measurable_compactCemetery_path_map R hnull (hA n)
    (E.lower_initial n) (E.upper_initial n) (hU n) (hI n) (scalarInteriorHorizon_pos n)
    (F.prefix_data n) (F.noise_cap n) (F.noise_bound n)
  choose V hV hVeq using hc
  have hG (t : ℝ≥0) := measurable_first_nonCemetery (fun n w => V n w t)
    (fun n => (measurable_pi_apply t).comp (hV n))
  choose G hGm hGe using hG
  refine ⟨fun w t => G t w, Measurable.of_eval hGm, ?_⟩
  filter_upwards [ae_all_iff.mpr hVeq,F.path_prefix] with ω hVω hFω
  funext t
  let w : RealPath := fun v => B v ω
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
    have hn' : V n w t ≠ ⊤ := by
      rw [hVω n t, ite_eq_left (show t < scalarInteriorExit (F.prefix_data n).path _ _ _ ω from hn)]
      exact EReal.coe_ne_top _
    obtain ⟨m,hm,he⟩ := (hGe t w).2 ⟨n,hn'⟩
    have hm' : t < F.clock m ω := by
      by_contra h
      apply hm
      rw [hVω m t, ite_eq_right (show ¬t < scalarInteriorExit (F.prefix_data m).path _ _ _ ω from h)]
    change G t w = _
    rw [lifetimeCemeteryPath,ite_eq_left ht,he,hVω m t,
      ite_eq_left (show t < scalarInteriorExit (F.prefix_data m).path _ _ _ ω from hm'),
      ← hFω m t hm'.le]
  · change G t w = _
    rw [lifetimeCemeteryPath,ite_eq_right ht]
    apply (hGe t w).1
    intro n
    have hn : ¬ t < F.clock n ω := fun hn => ht ((F.clock_lt_lifetime_coverage ω t).mpr ⟨n,hn⟩)
    rw [hVω n t, ite_eq_right (show ¬t < scalarInteriorExit (F.prefix_data n).path _ _ _ ω from hn)]

/-- Actual lifetime-killed coordinate paths on independent Brownian inputs
are independent as full path random variables. -/
theorem iIndepFun_lifetimeCemeteryPath_of_regular
    {ι : Type*} {D : ι → ℝ≥0 → Ω → ℝ} (hD : ∀ i, IsBrownianReal (D i) P)
    (hDa : ∀ i, StronglyAdapted ℱ (D i))
    (hindD : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (ℱ s) P)
    (hPaths : iIndepFun (fun i ω t => D i t ω) P)
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : ι → ℝ) (E : ∀ i, ScalarInteriorExhaustion I (x i))
    (F : ∀ i, ScalarInteriorFamily P (D i) (hD i) ℱ (hDa i) (hindD i) a b (E i)) :
    iIndepFun (fun i ω => lifetimeCemeteryPath (F i) ω) P := by
  choose G hG he using fun i => exists_measurable_lifetimeCemetery_path_map R hnull (F i)
  exact (hPaths.comp G hG).congr he

end InterlacingDiffusions.Stochastic.ScalarStartLaw
