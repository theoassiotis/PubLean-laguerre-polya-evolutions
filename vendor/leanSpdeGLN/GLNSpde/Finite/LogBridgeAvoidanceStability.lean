module

public import GLNSpde.Finite.LogBridgeAvoidanceBoundary

/-! Away from the zero-tangency events, a common bridge reference is
stable under compact-open perturbation of the endpoints and walls. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace GLNSpde
open Draft

/-- Compact-open convergence preserves the strict sign test away from
the tangency set. A negative value gives the opposite open test. -/
theorem eventually_bridgePositive_iff_of_tendsto {ι : Type*} {L : Filter ι}
    {a b : Time} {F : ι → C(Window a b, ℝ)} {f : C(Window a b, ℝ)}
    (hF : Tendsto F L (𝓝 f)) (hfree : f ∉ bridgeWindowTouchesZero) :
    ∀ᶠ n in L, (∀ t, 0 < F n t) ↔ (∀ t, 0 < f t) := by
  by_cases hp : ∀ t, 0 < f t
  · have hO : IsOpen {p : C(Window a b, ℝ) | ∀ t, 0 < p t} := by
      convert ContinuousMap.isOpen_setOfPred_mapsTo
        (isCompact_univ : IsCompact (univ : Set (Window a b))) (isOpen_Ioi (a := (0 : ℝ))) using 1
      ext p
      simp [mapsTo_univ_iff]
    exact (hF.eventually (hO.mem_nhds hp)).mono fun _ h => ⟨fun _ => hp, fun _ => h⟩
  · have hneg : ∃ t, f t < 0 := by
      by_contra! hn
      apply hfree
      obtain ⟨t, ht⟩ := not_forall.mp hp
      exact ⟨hn, t, le_antisymm (le_of_not_gt ht) (hn t)⟩
    obtain ⟨t, ht⟩ := hneg
    have he := ((continuous_eval_const t).continuousAt.tendsto.comp hF).eventually
      (Iio_mem_nhds ht)
    exact he.mono fun _ h => ⟨fun h' => (not_lt_of_gt (h' t) h).elim, fun h' => (hp h').elim⟩

/-- The compact-open bridge depends continuously on the two endpoints and
on its common underlying Brownian path. -/
theorem continuous_brownianBridge_data (a b : Time) :
    Continuous (fun q : (ℝ × ℝ) × Path ℝ => brownianBridge a b q.1.1 q.1.2 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have ht : Continuous (fun q : ((ℝ × ℝ) × Path ℝ) × Window a b => q.2.val-a) := by fun_prop
  have hfrac : Continuous (bridgeFraction a b) := by unfold bridgeFraction; fun_prop
  have hfrac' := hfrac.comp (continuous_snd :
    Continuous (Prod.snd : ((ℝ × ℝ) × Path ℝ) × Window a b → Window a b))
  have hB : Continuous (fun q : ((ℝ × ℝ) × Path ℝ) × Window a b => q.1.2 (q.2.val-a)) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk ht)
  have hE : Continuous (fun q : ((ℝ × ℝ) × Path ℝ) × Window a b => q.1.2 (b-a)) :=
    (continuous_eval_const _).comp (continuous_snd.comp continuous_fst)
  have hx : Continuous (fun q : ((ℝ × ℝ) × Path ℝ) × Window a b => q.1.1.1) := by fun_prop
  have hy : Continuous (fun q : ((ℝ × ℝ) × Path ℝ) × Window a b => q.1.1.2) := by fun_prop
  exact ((hx.add (hfrac'.mul (hy.sub hx))).add hB).sub (hfrac'.mul hE)

/-- Strict avoidance for a finite consecutive block with its adjacent
walls. The top block is modeled with no upper wall. -/
def bridgeStrictAvoidance {a b : Time} {k : ℕ} (lower : C(Window a b, ℝ))
    (upper : Option C(Window a b, ℝ)) (q : BridgePaths a b k) : Prop :=
  (∀ i j, i < j → ∀ t, q j t < q i t) ∧
  (∀ i t, lower t < q i t) ∧
  (∀ u, upper = some u → ∀ i t, q i t < u t)

/-- For a lower wall only, avoidance is eventually identical under
compact-open convergence of the candidates and wall, at every
tangency-free candidate. -/
theorem eventually_bridgeStrictAvoidance_iff_of_tendsto_lower
    {ι : Type*} {L : Filter ι} {a b : Time} {k : ℕ}
    {QN : ι → BridgePaths a b k} {q : BridgePaths a b k}
    {lN : ι → C(Window a b, ℝ)} {l : C(Window a b, ℝ)}
    (hQ : Tendsto QN L (𝓝 q)) (hl : Tendsto lN L (𝓝 l))
    (hfree : bridgeTangencyFree l none q) :
    ∀ᶠ n in L, bridgeStrictAvoidance (lN n) none (QN n) ↔ bridgeStrictAvoidance l none q := by
  have hc (i : Fin k) : Tendsto (fun n => QN n i) L (𝓝 (q i)) :=
    ((continuous_apply i).tendsto q).comp hQ
  have hp (i j : Fin k) : ∀ᶠ n in L, i < j →
      ((∀ t, QN n j t < QN n i t) ↔ (∀ t, q j t < q i t)) := by
    by_cases hij : i < j
    · have h := eventually_bridgePositive_iff_of_tendsto ((hc i).sub (hc j)) (hfree.1 i j hij)
      exact h.mono fun _ hn _ => by simpa only [ContinuousMap.sub_apply, sub_pos] using hn
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have hb (i : Fin k) : ∀ᶠ n in L, (∀ t, lN n t < QN n i t) ↔ (∀ t, l t < q i t) := by
    simpa only [ContinuousMap.sub_apply, sub_pos] using
      eventually_bridgePositive_iff_of_tendsto ((hc i).sub hl) (hfree.2.1 i)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hp i), eventually_all.mpr hb]
    with n hsep hlow
  exact ⟨fun h => ⟨fun i j hij => (hsep i j hij).mp (h.1 i j hij),
      fun i => (hlow i).mp (h.2.1 i), fun _ he => nomatch he⟩,
    fun h => ⟨fun i j hij => (hsep i j hij).mpr (h.1 i j hij),
      fun i => (hlow i).mpr (h.2.1 i), fun _ he => nomatch he⟩⟩

/-- The two-wall version of the same stability lemma. -/
theorem eventually_bridgeStrictAvoidance_iff_of_tendsto_twoWalls
    {ι : Type*} {L : Filter ι} {a b : Time} {k : ℕ}
    {QN : ι → BridgePaths a b k} {q : BridgePaths a b k}
    {lN uN : ι → C(Window a b, ℝ)} {l u : C(Window a b, ℝ)}
    (hQ : Tendsto QN L (𝓝 q)) (hl : Tendsto lN L (𝓝 l)) (hu : Tendsto uN L (𝓝 u))
    (hfree : bridgeTangencyFree l (some u) q) :
    ∀ᶠ n in L, bridgeStrictAvoidance (lN n) (some (uN n)) (QN n) ↔
      bridgeStrictAvoidance l (some u) q := by
  have hno : bridgeTangencyFree l none q := ⟨hfree.1, hfree.2.1, fun _ h => nomatch h⟩
  have hbot := eventually_bridgeStrictAvoidance_iff_of_tendsto_lower hQ hl hno
  have hup (i : Fin k) : ∀ᶠ n in L, (∀ t, QN n i t < uN n t) ↔ (∀ t, q i t < u t) := by
    have hc : Tendsto (fun n => QN n i) L (𝓝 (q i)) :=
      ((continuous_apply i).tendsto q).comp hQ
    simpa only [ContinuousMap.sub_apply, sub_pos] using
      eventually_bridgePositive_iff_of_tendsto (hu.sub hc) (hfree.2.2 u rfl i)
  filter_upwards [hbot, eventually_all.mpr hup] with n hbn hun
  constructor
  · intro h
    obtain ⟨hp, hl, _⟩ := hbn.mp ⟨h.1, h.2.1, fun _ he => nomatch he⟩
    exact ⟨hp, hl, fun v hv i => Option.some.inj hv ▸ (hun i).mp (h.2.2 (uN n) rfl i)⟩
  · intro h
    obtain ⟨hp, hl, _⟩ := hbn.mpr ⟨h.1, h.2.1, fun _ he => nomatch he⟩
    exact ⟨hp, hl, fun v hv i => Option.some.inj hv ▸ (hun i).mpr (h.2.2 u rfl i)⟩

end GLNSpde
