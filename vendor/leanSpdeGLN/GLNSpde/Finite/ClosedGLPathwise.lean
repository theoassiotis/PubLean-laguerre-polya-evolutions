module

public import GLNSpde.Finite.ClosedFiniteSDE
public import GLNSpde.Finite.LogParticleContraction
public import GLNSpde.Stochastic.ScalarMultiplicativeLog

/-! Deterministic finite GL uniqueness while the log variables are defined,
and continuation through every positive time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology BigOperators

namespace GLNSpde
open Draft

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- A weak-row integrating-factor path agrees with a positive log solution
with the same Brownian paths and initial condition. Closed positive starts
may have ties. Nonzero ties in the first path are allowed on a time-null set. -/
theorem glFinite_pathwise_of_integratingFactor (θ : ℝ)
    (x : Path (WPlus n)) (y : Path (ClosedLogRow n)) (w : Fin n → Path ℝ)
    (h0 : x 0 = closedExpReverseRow (y 0))
    (hxi : ∀ (i : Fin n) (T : Time),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (x r.toNNReal).val i) volume 0 (T : ℝ))
    (hx : ∀ (i : Fin n) (T : Time),
      (x T).val i * Real.exp (-w i T + (T : ℝ) / 2) -
          (x 0).val i * Real.exp (-w i 0) =
        timeIntegral (fun r => Real.exp (-w i r + (r : ℝ) / 2) * glFiniteDrift θ (x r).val i) T)
    (hxs : ∀ T : Time, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → (x r.toNNReal).val i = (x r.toNNReal).val j → (x r.toNNReal).val i = 0)
    (hyi : ∀ (i : Fin n) (T : Time),
      IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (y r.toNNReal).val i)
        volume 0 (T : ℝ))
    (hy : ∀ (i : Fin n) (T : Time),
      (y T).val i - (y 0).val i - timeIntegral (fun r => glLogParticleDrift θ (y r).val i) T =
        w i.rev T - w i.rev 0)
    (hys : ∀ t : Time, 0 < t → StrictMono (y t).val) :
    ∀ T, x T = closedExpReverseRow (y T) := by
  let L (t : Time) (i : Fin n) := Real.log ((x t).val i.rev)
  have hL0 : L 0 = (y 0).val := by
    funext i
    simp [L, h0, closedExpReverseRow, Fin.rev_rev]
  have hLocal (T : Time) (hpos : ∀ t ≤ T, ∀ i, 0 < (x t).val i) :
      x T = closedExpReverseRow (y T) := by
    have hDrift (t : Time) (ht : t ≤ T) (i : Fin n) :
        glLogParticleDrift θ (L t) i =
          glFiniteDrift θ (x t).val i.rev / (x t).val i.rev - 1 / 2 := by
      rw [← glFiniteDrift_exp_div]
      have hrow : (fun j => Real.exp (L t j)) = fun j => (x t).val j.rev := by
        funext j
        exact Real.exp_log (hpos t ht _)
      have he : glFiniteDrift θ (fun j => (x t).val j.rev) i =
          glFiniteDrift θ (x t).val i.rev := glFiniteDrift_comp_equiv θ (x t).val Fin.revPerm i
      rw [hrow, he, Real.exp_log (hpos t ht i.rev)]
    have hLog (i : Fin n) (s : Time) (hs : s ≤ T) :=
      log_of_multiplicativeFactor_on_window (fun t => (x t).val i.rev) (w i.rev)
        (fun t => glFiniteDrift θ (x t).val i.rev)
        (((continuous_apply i.rev).comp continuous_subtype_val).comp x.continuous)
        (w i.rev).continuous s (fun t ht => hpos t (ht.trans hs) i.rev) (hxi i.rev s)
        (fun t _ => hx i.rev t)
    have hLi (i : Fin n) : IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (L r.toNNReal) i)
        volume 0 (T : ℝ) := by
      refine (intervalIntegrable_congr ?_).mp (hLog i T le_rfl).1
      intro r hr
      have hru := uIoc_subset_uIcc hr
      rw [uIcc_of_le T.coe_nonneg] at hru
      exact (hDrift _ (Real.toNNReal_le_iff_le_coe.mpr hru.2) i).symm
    have hLe (i : Fin n) (s : Time) (hs : s ≤ T) :
        L s i - L 0 i - timeIntegral (fun r => glLogParticleDrift θ (L r) i) s =
          w i.rev s - w i.rev 0 := by
      have he : timeIntegral (fun r => glLogParticleDrift θ (L r) i) s =
          timeIntegral (fun t => glFiniteDrift θ (x t).val i.rev / (x t).val i.rev - 1 / 2) s := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le s.coe_nonneg] at hr
        exact hDrift _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2 : r.toNNReal ≤ s).trans hs) i
      rw [he]
      exact (hLog i s hs).2
    have hStrict : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
        StrictMono (L r.toNNReal) ∧ StrictMono (y r.toNNReal).val := by
      filter_upwards [hxs T, ae_restrict_mem measurableSet_Ioc] with r hrt hr
      have hrtop : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      refine ⟨?_, hys _ (Real.toNNReal_pos.mpr hr.1)⟩
      intro i j hij
      have hidx : j.rev < i.rev := Fin.rev_strictAnti hij
      have hne : (x r.toNNReal).val i.rev ≠ (x r.toNNReal).val j.rev := fun h =>
        (hpos _ hrtop i.rev).ne' (hrt _ _ hidx.ne' h)
      exact Real.log_lt_log (hpos _ hrtop i.rev)
        (lt_of_le_of_ne ((x r.toNNReal).property.1 hidx.le) hne)
    have hc := glLogParticle_contraction θ (fun r : ℝ => L r.toNNReal)
      (fun r : ℝ => (y r.toNNReal).val) (fun r i => w i.rev r.toNNReal - w i.rev 0)
      T.coe_nonneg hLi (fun i => hyi i T) ?_ ?_ hStrict
    · simp only [Real.toNNReal_zero, Real.toNNReal_coe, hL0, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero] at hc
      apply Subtype.ext
      funext j
      have hsq : (L T j.rev - (y T).val j.rev) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (f := fun i => (L T i - (y T).val i) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j.rev)).trans hc
      have hj : L T j.rev = (y T).val j.rev := by nlinarith
      simp only [L, Fin.rev_rev] at hj
      change (x T).val j = Real.exp ((y T).val j.rev)
      rw [← hj, Real.exp_log (hpos _ le_rfl j)]
    · intro r hr i
      have h := hLe i r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      simp only [timeIntegral, Real.coe_toNNReal _ hr.1] at h
      simp only [Real.toNNReal_zero]
      linarith only [h]
    · intro r hr i
      have h := hy i r.toNNReal
      simp only [timeIntegral, Real.coe_toNNReal _ hr.1] at h
      simp only [Real.toNNReal_zero]
      linarith only [h]
  let A : Set Time := {T | ∀ t ≤ T, x t = closedExpReverseRow (y t)}
  have hAc : IsClosed A := by
    have he : A = ⋂ t : Time, {T | x (min t T) = closedExpReverseRow (y (min t T))} := by
      ext T
      simp only [A, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h t => h _ (min_le_right _ _), fun h t ht => by simpa only [min_eq_left ht] using h t⟩
    rw [he]
    apply isClosed_iInter
    intro t
    exact isClosed_eq (x.continuous.comp (continuous_const.min continuous_id))
      (closedExpReverseRow_continuous.comp (y.continuous.comp (continuous_const.min continuous_id)))
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro T hT
    have hc (i : Fin n) : Continuous (fun t => (x t).val i) :=
      ((continuous_apply i).comp continuous_subtype_val).comp x.continuous
    have hTpos (i : Fin n) : 0 < (x T).val i := by
      rw [hT T le_rfl]
      exact Real.exp_pos _
    have ho : IsOpen {t : Time | ∀ i, 0 < (x t).val i} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i)
    have hevent : {t : Time | ∀ i, 0 < (x t).val i} ∈ 𝓝 T := ho.mem_nhds hTpos
    obtain ⟨b, hTb, hb⟩ := exists_Ico_subset_of_mem_nhds hevent (exists_gt T)
    refine mem_of_superset (Iio_mem_nhds hTb) ?_
    intro S hSb t ht
    apply hLocal t
    intro u hu i
    by_cases hle : u ≤ T
    · rw [hT u hle]
      exact Real.exp_pos _
    · exact hb ⟨le_of_not_ge hle, (hu.trans ht).trans_lt hSb⟩ i
  have hA0 : (0 : Time) ∈ A := fun t ht => by
    rw [le_bot_iff.mp ht]
    exact h0
  have hA := (show IsClopen A from ⟨hAc, hAo⟩).eq_univ ⟨0, hA0⟩
  intro T
  have hT : T ∈ A := hA ▸ mem_univ _
  exact hT _ le_rfl

end GLNSpde
