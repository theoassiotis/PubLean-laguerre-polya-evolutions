module

public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLamperti

/-! A coefficient chart through both finite regular endpoints with the
literal coefficients and both dual drift traces from (BC+). -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace InterlacingDiffusions

private theorem continuousOn_Icc_of_Ioo_limits {f : ℝ → ℝ} {l u : ℝ}
    (hlu : l < u) (hf : ContinuousOn f (Ioo l u))
    (hl : Tendsto f (𝓝[Ioo l u] l) (𝓝 (f l)))
    (hu : Tendsto f (𝓝[Ioo l u] u) (𝓝 (f u))) : ContinuousOn f (Icc l u) := by
  have hSet : Icc l u = insert l (insert u (Ioo l u)) := by
    ext z
    simp only [mem_Icc, mem_insert_iff, mem_Ioo]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases lt_or_eq_of_le h₁ with h₁ | rfl
      · rcases lt_or_eq_of_le h₂ with h₂ | rfl
        · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | h)
      · exact ⟨le_rfl, hlu.le⟩
      · exact ⟨hlu.le, le_rfl⟩
      · exact ⟨h.1.le, h.2.le⟩
  intro z hz
  rcases lt_or_eq_of_le hz.1 with hzL | hzL
  · rcases lt_or_eq_of_le hz.2 with hzU | hzU
    · exact (hf.continuousAt (Ioo_mem_nhds hzL hzU)).continuousWithinAt
    · subst z
      change Tendsto f (𝓝[Icc l u] u) (𝓝 (f u))
      rw [hSet, nhdsWithin_insert_of_ne hlu.ne.symm, nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds f u, hu⟩
  · subst z
    change Tendsto f (𝓝[Icc l u] l) (𝓝 (f l))
    rw [hSet, nhdsWithin_insert, nhdsWithin_insert_of_ne hlu.ne]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds f l, hl⟩

/-- A global regular chart preserves the literal diffusion and drift on
the closed interval and the literal dual drift on the open interval. Its
dual coefficients at each endpoint are the respective finite limits. -/
structure ScalarTwoRegularExtension (a b : ℝ → ℝ) (l u : ℝ) where
  diffusion : ℝ → ℝ
  drift : ℝ → ℝ
  regular : ScalarDiffusionRegularOn diffusion drift univ
  diffusion_eq : EqOn diffusion a (Icc l u)
  drift_eq : EqOn drift b (Icc l u)
  dual_drift_eq : EqOn (fun z => deriv diffusion z - drift z)
    (fun z => deriv a z - b z) (Ioo l u)
  dual_drift_lower_trace : Tendsto (fun z => deriv a z - b z) (𝓝[Ioo l u] l)
    (𝓝 (deriv diffusion l - drift l))
  dual_drift_upper_trace : Tendsto (fun z => deriv a z - b z) (𝓝[Ioo l u] u)
    (𝓝 (deriv diffusion u - drift u))

namespace ScalarTwoRegularExtension

variable {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)

/-- The extended dual drift retains the original differential expression
on the interior, with the finite traces at the physical walls. -/
def dualDrift (x : ℝ) : ℝ := deriv E.diffusion x - E.drift x

theorem source_generator_eq {x : ℝ} (hx : x ∈ Icc l u) (f : ℝ → ℝ) :
    E.diffusion x * deriv (deriv f) x + E.drift x * deriv f x =
      a x * deriv (deriv f) x + b x * deriv f x := by
  rw [E.diffusion_eq hx, E.drift_eq hx]

/-- The physical scale density preserves its normalization through both
regular walls when the anchor lies in the physical compact interval. -/
theorem scaleDensity_eq {c x : ℝ} (hc : c ∈ Icc l u) (hx : x ∈ Icc l u) (k : ℝ) :
    scalarScaleDensity E.diffusion E.drift c k x = scalarScaleDensity a b c k x := by
  have h : (∫ z in c..x, E.drift z / E.diffusion z) = ∫ z in c..x, b z / a z := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hm := uIcc_subset_Icc hc hx hz
    change E.drift z / E.diffusion z = b z / a z
    rw [E.diffusion_eq hm, E.drift_eq hm]
  simp only [scalarScaleDensity, h]

theorem dual_source_generator_eq {x : ℝ} (hx : x ∈ Ioo l u) (f : ℝ → ℝ) :
    E.diffusion x * deriv (deriv f) x + E.dualDrift x * deriv f x =
      a x * deriv (deriv f) x + (deriv a x - b x) * deriv f x := by
  have hDual : E.dualDrift x = deriv a x - b x := E.dual_drift_eq hx
  rw [E.diffusion_eq (Ioo_subset_Icc_self hx), hDual]

/-- The same coefficient chart works when the roles of the absorbed and
reflected generators exchange. Both original drift traces are recovered. -/
def swap (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u) (hlu : l < u) :
    ScalarTwoRegularExtension a E.dualDrift l u where
  diffusion := E.diffusion
  drift := E.dualDrift
  regular := E.regular.dual
  diffusion_eq := E.diffusion_eq
  drift_eq := fun _ _ => rfl
  dual_drift_eq := by
    intro z hz
    have h : E.dualDrift z = deriv a z - b z := E.dual_drift_eq hz
    change deriv E.diffusion z - E.dualDrift z = deriv a z - E.dualDrift z
    calc
      _ = E.drift z := sub_sub_cancel _ _
      _ = b z := E.drift_eq (Ioo_subset_Icc_self hz)
      _ = _ := by rw [h, sub_sub_cancel]
  dual_drift_lower_trace := by
    change Tendsto (fun z => deriv a z - E.dualDrift z) (𝓝[Ioo l u] l)
      (𝓝 (deriv E.diffusion l - (deriv E.diffusion l - E.drift l)))
    rw [sub_sub_cancel, E.drift_eq ⟨le_rfl, hlu.le⟩]
    apply Dₗ.drift_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : E.dualDrift z = deriv a z - b z := E.dual_drift_eq hz
    change b z = deriv a z - E.dualDrift z
    rw [h, sub_sub_cancel]
  dual_drift_upper_trace := by
    change Tendsto (fun z => deriv a z - E.dualDrift z) (𝓝[Ioo l u] u)
      (𝓝 (deriv E.diffusion u - (deriv E.diffusion u - E.drift u)))
    rw [sub_sub_cancel, E.drift_eq ⟨hlu.le, le_rfl⟩]
    apply Dᵤ.drift_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : E.dualDrift z = deriv a z - b z := E.dual_drift_eq hz
    change b z = deriv a z - E.dualDrift z
    rw [h, sub_sub_cancel]

theorem swap_dualDrift (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u) (hlu : l < u) :
    (E.swap Dₗ Dᵤ hlu).dualDrift = E.drift := by
  funext z
  change deriv E.diffusion z - (deriv E.diffusion z - E.drift z) = E.drift z
  exact sub_sub_cancel _ _

end ScalarTwoRegularExtension

/-- The two endpoint limits in (BC+) give one common exact coefficient
extension across both physical walls. -/
theorem exists_scalarTwoRegularExtension_of_bcPlus
    {a b : ℝ → ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hlu : l < u) (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u) :
    Nonempty (ScalarTwoRegularExtension a b l u) := by
  obtain ⟨dₗ, hdₗ⟩ := Dₗ.dual_drift_limit
  obtain ⟨dᵤ, hdᵤ⟩ := Dᵤ.dual_drift_limit
  have hac := continuousOn_Icc_of_Ioo_limits hlu R.diffusion.continuousOn Dₗ.diffusion_limit Dᵤ.diffusion_limit
  have hbc := continuousOn_Icc_of_Ioo_limits hlu R.drift Dₗ.drift_limit Dᵤ.drift_limit
  have haPos (z : ℝ) (hz : z ∈ Icc l u) : 0 < a z := by
    rcases lt_or_eq_of_le hz.1 with hzL | rfl
    · rcases lt_or_eq_of_le hz.2 with hzU | rfl
      · exact R.positive z ⟨hzL, hzU⟩
      · exact Dᵤ.positive
    · exact Dₗ.positive
  let a' (z : ℝ) := if z = l then dₗ + b l else if z = u then dᵤ + b u else deriv a z
  have ha'e : EqOn a' (deriv a) (Ioo l u) := fun z hz => by
    simp only [a', ite_eq_right (ne_of_gt hz.1), ite_eq_right (ne_of_lt hz.2)]
  have ha'L : a' l = dₗ + b l := ite_eq_left rfl
  have ha'U : a' u = dᵤ + b u := by
    change (if u = l then dₗ + b l else if u = u then dᵤ + b u else deriv a u) = dᵤ + b u
    rw [ite_eq_right hlu.ne.symm, ite_eq_left rfl]
  have hTrace (e d : ℝ)
      (hd : Tendsto (fun z => deriv a z - b z) (𝓝[Ioo l u] e) (𝓝 d))
      (hb : Tendsto b (𝓝[Ioo l u] e) (𝓝 (b e))) (he : a' e = d + b e) :
      Tendsto a' (𝓝[Ioo l u] e) (𝓝 (a' e)) := by
    rw [he]
    have h : Tendsto (deriv a) (𝓝[Ioo l u] e) (𝓝 (d + b e)) := by
      simpa only [sub_add_cancel] using hd.add hb
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ha'e hz).symm
  have ha'c : ContinuousOn a' (Icc l u) :=
    continuousOn_Icc_of_Ioo_limits hlu
      ((R.diffusion.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).congr ha'e)
      (hTrace l dₗ hdₗ Dₗ.drift_limit ha'L) (hTrace u dᵤ hdᵤ Dᵤ.drift_limit ha'U)
  obtain ⟨A, hA, hAp, hAe, hA'⟩ := exists_compact_positive_C1_extension R.isOpen R.diffusion
    hlu (show l ∈ Icc l u from ⟨le_rfl, hlu.le⟩) (Subset.rfl) hac haPos ha'c ha'e
  let B (z : ℝ) := b (projIcc l u hlu.le z)
  have hB : Continuous B := (continuousOn_iff_continuous_domRestrict.mp hbc).comp continuous_projIcc
  have hBe : EqOn B b (Icc l u) := by
    intro z hz
    simp only [B, projIcc_of_mem _ hz]
  have hDual : EqOn (fun z => deriv A z - B z) (fun z => deriv a z - b z) (Ioo l u) := by
    intro z hz
    have hz' := Ioo_subset_Icc_self hz
    exact congrArg₂ Sub.sub ((hA' hz').trans (ha'e hz)) (hBe hz')
  have hDL : deriv A l - B l = dₗ := by
    rw [hA' ⟨le_rfl, hlu.le⟩, hBe ⟨le_rfl, hlu.le⟩, ha'L, add_sub_cancel_right]
  have hDU : deriv A u - B u = dᵤ := by
    rw [hA' ⟨hlu.le, le_rfl⟩, hBe ⟨hlu.le, le_rfl⟩, ha'U, add_sub_cancel_right]
  exact ⟨⟨A, B, ⟨isOpen_univ, ordConnected_univ, hA.contDiffOn, fun z _ => hAp z,
    hB.continuousOn⟩, hAe, hBe, hDual, hDL.symm ▸ hdₗ, hDU.symm ▸ hdᵤ⟩⟩

end InterlacingDiffusions
