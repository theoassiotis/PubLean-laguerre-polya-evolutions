module

public import GLNSpde.Entire.SignedCanonicalPath
public import GLNSpde.Finite.HPPolynomialItoLaw
public import GLNSpde.Stochastic.StoppedMartingale

/-! Exact finite polynomial recovery and transfer of local martingales to
the genuine polynomial path filtration. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

/-- Recover a rank-n raw row from signed canonical data. On a finite
polynomial this is the exact inverse, with zeros retained at fixed rank. -/
noncomputable def hpFiniteRowRecovery (n : ℕ) : C(LP (1 / 2), W n) where
  toFun f := ⟨fun i => (n : ℝ) *
      ((signedCanonicalHomeomorph.symm f).1.1 i - (signedCanonicalHomeomorph.symm f).1.2.1 i.rev), by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    apply sub_le_sub
    · exact (signedCanonicalHomeomorph.symm f).2.1.1 hij
    · exact (signedCanonicalHomeomorph.symm f).2.2.1.1 (Fin.rev_le_rev.mpr hij)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hc := signedCanonicalHomeomorph.symm.continuous
    have hp : Continuous (fun v : Upsilon => v.1.1 i) :=
      (continuous_apply (i : ℕ)).comp (continuous_fst.comp continuous_subtype_val)
    have hm : Continuous (fun v : Upsilon => v.1.2.1 i.rev) :=
      (continuous_apply (i.rev : ℕ)).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    exact continuous_const.mul ((hp.comp hc).sub (hm.comp hc))

theorem hpFiniteRowRecovery_inverse {n : ℕ} (hn : n ≠ 0) (x : W n) :
    hpFiniteRowRecovery n (finiteSignedPolynomial n x) = x := by
  apply Subtype.ext
  ext i
  rw [finiteSignedPolynomial_eq_canonical]
  change (n : ℝ) * ((signedCanonicalHomeomorph.symm (signedCanonicalHomeomorph (finiteSignedState x))).1.1 i -
    (signedCanonicalHomeomorph.symm (signedCanonicalHomeomorph (finiteSignedState x))).1.2.1 i.rev) = x.1 i
  rw [Homeomorph.symm_apply_apply]
  rw [finiteSignedState_data]
  simp only [signedEmbedding, zeroPad, dite_eq_left i.isLt, dite_eq_left i.rev.isLt]
  change (n : ℝ) * (max (scaledRow x.1 i) 0 - max (-(scaledRow x.1 i.rev.rev)) 0) = x.1 i
  rw [Fin.rev_rev]
  have hmax : max (scaledRow x.1 i) 0 - max (-(scaledRow x.1 i)) 0 = scaledRow x.1 i := by
    rcases le_total (scaledRow x.1 i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  rw [hmax]
  unfold scaledRow
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- Local martingales descend through a measurable path retraction when
both maps preserve the actual past. -/
theorem hp_isLocalMartingale_map_of_retraction
    {S T : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : PathLaw S) (Q : Path S → Path T) (R : Path T → Path S)
    (hQ : Measurable Q) (hR : Measurable R) (hRQ : ∀ᵐ p ∂(μ : Measure (Path S)), R (Q p) = p)
    (hQF : ∀ t, (pathFiltration (S := T) t).comap Q ≤ pathFiltration (S := S) t)
    (hRF : ∀ t, (pathFiltration (S := S) t).comap R ≤ pathFiltration (S := T) t)
    (X : Process (Path T) ℝ) (hXa : StronglyAdapted pathFiltration X)
    (hXc : ∀ p, Continuous (fun t => X t p))
    (hX : isLocalMartingale (μ : Measure (Path S)) pathFiltration (fun t p => X t (Q p))) :
    isLocalMartingale ((μ : Measure (Path S)).map Q) pathFiltration X := by
  obtain ⟨τ, hτ, hEx, hM⟩ := hX
  refine ⟨fun k p => τ k (R p), ?_, ?_, ?_⟩
  · intro k t
    exact hRF t _ ⟨{p | τ k p ≤ t}, hτ k t, rfl⟩
  · have hτbase (k : ℕ) : Measurable (τ k) := by
      apply measurable_of_Iic
      intro t
      cases t with
      | top => simp
      | coe t => exact pathFiltration.le t _ (hτ k t)
    have hτm (k : ℕ) : Measurable (fun p => τ k (R p)) := (hτbase k).comp hR
    apply (ae_map_iff hQ.aemeasurable ?_).mpr
    · filter_upwards [hEx, hRQ] with p hp he
      simpa only [he] using hp
    · simp only [Monotone, Filter.eventually_atTop]
      measurability
  · intro k
    have hs : IsStoppingTime pathFiltration (fun p => τ k (R p)) := by
      intro t
      exact hRF t _ ⟨{p | τ k p ≤ t}, hτ k t, rfl⟩
    apply martingale_of_map hQ hQF (hXa.stoppedProcess hXc hs)
    apply (hM k).congr
    · intro t
      exact ((hXa.stoppedProcess hXc hs) t).comp_measurable
        (measurable_iff_comap_le.mpr (hQF t))
    · intro t
      filter_upwards [hRQ] with p hp
      simp only [stoppedProcess, hp]

/-- Complex local martingale transfer for continuous state retractions. -/
theorem hp_isComplexLocalMartingale_map_of_state_retraction
    {S T : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : PathLaw S) (q : C(S, T)) (r : C(T, S))
    (hRQ : ∀ᵐ p ∂(μ : Measure (Path S)), ∀ t, r (q (p t)) = p t)
    (X : Process (Path T) ℂ)
    (hXa : ∀ t, Measurable[pathFiltration t] (X t))
    (hXc : ∀ p, Continuous (fun t => X t p))
    (hX : isComplexLocalMartingale (μ : Measure (Path S)) pathFiltration
      (fun t p => X t (q.comp p))) :
    isComplexLocalMartingale ((μ : Measure (Path S)).map (fun p => q.comp p)) pathFiltration X := by
  have hQF (t : Time) : (pathFiltration (S := T) t).comap (fun p : Path S => q.comp p) ≤
      pathFiltration (S := S) t :=
    pathFiltration_comap_le pathFiltration _
      (fun t => q.continuous.measurable.comp (pathFiltration_measurable_eval t t le_rfl)) t
  have hRF (t : Time) : (pathFiltration (S := S) t).comap (fun p : Path T => r.comp p) ≤
      pathFiltration (S := T) t :=
    pathFiltration_comap_le pathFiltration _
      (fun t => r.continuous.measurable.comp (pathFiltration_measurable_eval t t le_rfl)) t
  have hInv : ∀ᵐ p ∂(μ : Measure (Path S)), r.comp (q.comp p) = p :=
    hRQ.mono fun p hp => ContinuousMap.ext hp
  constructor
  · exact hp_isLocalMartingale_map_of_retraction μ _ _ q.continuous_postcomp.measurable
      r.continuous_postcomp.measurable hInv hQF hRF (fun t p => (X t p).re)
      (fun t => (Complex.continuous_re.measurable.comp (hXa t)).stronglyMeasurable)
      (fun p => Complex.continuous_re.comp (hXc p)) hX.1
  · exact hp_isLocalMartingale_map_of_retraction μ _ _ q.continuous_postcomp.measurable
      r.continuous_postcomp.measurable hInv hQF hRF (fun t p => (X t p).im)
      (fun t => (Complex.continuous_im.measurable.comp (hXa t)).stronglyMeasurable)
      (fun p => Complex.continuous_im.comp (hXc p)) hX.2

/-- An indistinguishable continuous adapted version has the same local
martingale property, with the original localizing sequence. -/
theorem hp_isLocalMartingale_congr {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration Time mΩ} {X Y : Process Ω ℝ}
    (h : isLocalMartingale P F X) (hYa : StronglyAdapted F Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) : isLocalMartingale P F Y := by
  obtain ⟨τ, hτ, hEx, hM⟩ := h
  refine ⟨τ, hτ, hEx, fun k => (hM k).congr (hYa.stoppedProcess hYc (hτ k)) ?_⟩
  intro t
  filter_upwards [he] with ω hω
  exact hω _

theorem hp_isComplexLocalMartingale_congr {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration Time mΩ} {X Y : Process Ω ℂ}
    (h : isComplexLocalMartingale P F X) (hYa : ∀ t, Measurable[F t] (Y t))
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) : isComplexLocalMartingale P F Y := by
  constructor
  · exact hp_isLocalMartingale_congr h.1
      (fun t => (Complex.continuous_re.measurable.comp (hYa t)).stronglyMeasurable)
      (fun ω => Complex.continuous_re.comp (hYc ω))
      (he.mono fun ω hω t => congrArg Complex.re (hω t))
  · exact hp_isLocalMartingale_congr h.2
      (fun t => (Complex.continuous_im.measurable.comp (hYa t)).stronglyMeasurable)
      (fun ω => Complex.continuous_im.comp (hYc ω))
      (he.mono fun ω hω t => congrArg Complex.im (hω t))

end GLNSpde
