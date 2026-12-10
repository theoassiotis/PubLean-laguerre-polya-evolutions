module

public import MatrixBougerol.GeneralL2SDEUniqueness





@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralL2SDEUniqueness MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.L2PicardContraction MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.GeneralSDEInitialStability

/-- Actual canonical solutions in the produced finite-prefix L² class are
mean-square stable in their deterministic initial state. The rate may depend
on the fixed horizon; no expected-energy inequality is an input. -/
theorem globally_lipschitz_initial_stability_in_uniformL2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσ : ∀ i a, LipschitzWith Lσ (fun z => σ z i a))
    (x₀ y₀ : Fin n → ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    (hXcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ (A : ℝ))
    (hYcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, ‖Y s ω‖ ^ 2 ∂P) ≤ (A : ℝ))
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[P] fun ω => y₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (Y t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω) :
    ∀ T t : ℝ≥0, t ≤ T → (∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P) ≤
      4 * n * ‖x₀-y₀‖ ^ 2 * Real.exp (finiteDriverPicardRate n m 0 0 Lb Lσ T * t) := by
  classical
  let I := fun i a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
    (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (hσ i a).continuous.comp hc)
  let J := fun i a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (Y t ω) i a)
    (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hYa t))
    (hYc.mono fun _ hc => (hσ i a).continuous.comp hc)
  have hIt i a T : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
      I i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H := by
    have hp := lipschitz_state_horizon_memLp ℱ n _ Lσ (hσ i a) X hXa hXc hX2 hXcap T
    exact ⟨continuousPredictableL2Input ℱ _ _ _ T hp,
      continuousPredictableL2Input_coeFn ℱ _ _ _ T hp,
      continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a) _ _ _ T hp⟩
  have hJt i a T : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i a) T ∧
      J i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H := by
    have hp := lipschitz_state_horizon_memLp ℱ n _ Lσ (hσ i a) Y hYa hYc hY2 hYcap T
    exact ⟨continuousPredictableL2Input ℱ _ _ _ T hp,
      continuousPredictableL2Input_coeFn ℱ _ _ _ T hp,
      continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a) _ _ _ T hp⟩
  have hcoordinate (T : ℝ≥0) (j : Fin n) (t : ℝ≥0) (ht : t ≤ T) :
      (∫ ω, (X t ω j - Y t ω j)^2 ∂P) ≤
        4 * ‖x₀-y₀‖ ^ 2 * Real.exp (finiteDriverPicardRate n m 0 0 Lb Lσ T * t) := by
    obtain ⟨AX, hAX⟩ := hXcap T
    obtain ⟨AY, hAY⟩ := hYcap T
    let A : ℝ := 2 * AX + 2 * AY
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hbase j s (hs : s ≤ T) : (∫ ω, (X s ω j - Y s ω j) ^ 2 ∂P) ≤ A := by
      have hsq (Z : Ω → Fin n → ℝ) (hZ : MemLp Z 2 P) :
          (∫ ω, Z ω j ^ 2 ∂P) ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
        apply integral_mono (hZ.eval j).integrable_sq hZ.norm.integrable_sq
        intro ω
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (Z ω) j) 2
      calc
        _ ≤ ∫ ω, 2 * X s ω j ^ 2 + 2 * Y s ω j ^ 2 ∂P := by
          apply integral_mono ((hX2 s).eval j |>.sub ((hY2 s).eval j)).integrable_sq
            ((((hX2 s).eval j).integrable_sq.const_mul 2).add (((hY2 s).eval j).integrable_sq.const_mul 2))
          intro ω
          change (X s ω j - Y s ω j) ^ 2 ≤ 2 * X s ω j ^ 2 + 2 * Y s ω j ^ 2
          nlinarith only [sq_nonneg (X s ω j + Y s ω j)]
        _ = 2 * (∫ ω, X s ω j ^ 2 ∂P) + 2 * (∫ ω, Y s ω j ^ 2 ∂P) := by
          rw [integral_add (((hX2 s).eval j).integrable_sq.const_mul 2)
            (((hY2 s).eval j).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ A := by
          have hx := (hsq (X s) (hX2 s)).trans (hAX s hs)
          have hy := (hsq (Y s) (hY2 s)).trans (hAY s hs)
          dsimp only [A]
          linarith only [hx, hy]
    let ρ := finiteDriverPicardRate n m 0 0 Lb Lσ T
    let D := 4 * ‖x₀-y₀‖ ^ 2
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hρ : 0 < ρ := finiteDriverPicardRate_pos n m 0 0 Lb Lσ T
    have hδ l : (x₀ l-y₀ l)^2 ≤ ‖x₀-y₀‖ ^ 2 := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x₀-y₀) l) 2
    have hgeo : ∀ k l u, u ≤ T → (∫ ω, (X u ω l-Y u ω l)^2 ∂P) ≤
        (D+A*(1/2:ℝ)^k)*Real.exp (ρ*u) := by
      intro k
      induction k with
      | zero =>
        intro l u hu
        have he : 1 ≤ Real.exp (ρ*u) := Real.one_le_exp_iff.mpr (by positivity)
        have hb0 := hbase l u hu
        simp only [pow_zero, mul_one]
        nlinarith only [hb0,hA,hD,he]
      | succ k ih =>
        intro l u hu
        choose H hH hIH using fun a => hIt l a u
        choose G hG hJG using fun a => hJt l a u
        let w := fun s : ℝ≥0 => (D+A*(1/2:ℝ)^k)*Real.exp (ρ*s)
        have hw : Continuous w := continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe))
        have hV : (fun ω => Y u ω l+(x₀ l-y₀ l)) =ᵐ[P] fun ω => x₀ l +
            (∫ r in Ioc (0:ℝ) (u:ℝ), b (Y r.toNNReal ω) l) + ∑ a, J l a u ω := by
          filter_upwards [hYeq l u] with ω hy
          change Y u ω l = y₀ l + _ + ∑ a, J l a u ω at hy
          linarith only [hy]
        have hc := finite_driver_successor_profile_bound n m B (fun a => (hB a).toIsPreBrownianReal)
          ℱ hBa hind (fun z => b z l) (fun z a => σ z l a) Lb Lσ (hb l) (hσ l)
          X Y hXa hYa hXc hYc (fun i t => (hX2 t).eval i) (fun i t => (hY2 t).eval i)
          w hw u (fun i s hs => ih i s (hs.trans hu)) (fun _ => x₀ l)
          (fun ω => X u ω l) (fun ω => Y u ω l+(x₀ l-y₀ l)) ((hX2 u).eval l)
          (((hY2 u).eval l).add (memLp_const _))
          (fun a => I l a u) (fun a => J l a u) H G hH hG hIH hJG (hXeq l u) hV
        have hcenter : MemLp (fun ω => X u ω l-(Y u ω l+(x₀ l-y₀ l))) 2 P :=
          ((hX2 u).eval l).sub (((hY2 u).eval l).add (memLp_const _))
        have htri : (∫ ω, (X u ω l-Y u ω l)^2 ∂P) ≤
            2*(x₀ l-y₀ l)^2 + 2*(∫ ω, (X u ω l-(Y u ω l+(x₀ l-y₀ l)))^2 ∂P) := by
          calc
            _ ≤ ∫ ω, 2*(x₀ l-y₀ l)^2 + 2*(X u ω l-(Y u ω l+(x₀ l-y₀ l)))^2 ∂P := by
              apply integral_mono (((hX2 u).eval l).sub ((hY2 u).eval l)).integrable_sq
                ((integrable_const _).add (hcenter.integrable_sq.const_mul 2))
              intro ω
              change (X u ω l-Y u ω l)^2 ≤
                2*(x₀ l-y₀ l)^2 + 2*(X u ω l-(Y u ω l+(x₀ l-y₀ l)))^2
              nlinarith only [sq_nonneg ((X u ω l-(Y u ω l+(x₀ l-y₀ l)))-(x₀ l-y₀ l))]
            _ = _ := by
              rw [integral_add (integrable_const _) (hcenter.integrable_sq.const_mul 2),
                integral_const_mul, integral_const_mul]
              simp
        have hcoef : 0 ≤ D+A*(1/2:ℝ)^k := by positivity
        have hquarter := finite_driver_exponential_profile_step n m 0 0 Lb Lσ T
          (D+A*(1/2:ℝ)^k) hcoef 0 u hu
        simp only [Nat.zero_add, pow_zero, mul_one, pow_one] at hquarter
        have hhalf : 4*n*((u:ℝ)*(Lb:ℝ)^2+(m:ℝ)^2*(Lσ:ℝ)^2)*
            (∫ r in Ioc (0:ℝ) (u:ℝ), w r.toNNReal) ≤
            (D+A*(1/2:ℝ)^k)*Real.exp (ρ*u)/2 := by
          change 2*n*((u:ℝ)*(Lb:ℝ)^2+(m:ℝ)^2*(Lσ:ℝ)^2)*
            (∫ r in Ioc (0:ℝ) (u:ℝ), w r.toNNReal) ≤
            (D+A*(1/2:ℝ)^k)*Real.exp (ρ*u)*(1/4:ℝ) at hquarter
          linarith only [hquarter]
        have he : 1 ≤ Real.exp (ρ*u) := Real.one_le_exp_iff.mpr (by positivity)
        have hinit : 2*(x₀ l-y₀ l)^2 ≤ D*Real.exp (ρ*u)/2 := by
          have hd := le_mul_of_one_le_right (sq_nonneg ‖x₀-y₀‖) he
          dsimp only [D]
          nlinarith only [hδ l,hd]
        calc
          _ ≤ 2*(x₀ l-y₀ l)^2 + 4*n*((u:ℝ)*(Lb:ℝ)^2+(m:ℝ)^2*(Lσ:ℝ)^2)*
              (∫ r in Ioc (0:ℝ) (u:ℝ), w r.toNNReal) := by linarith only [htri,hc]
          _ ≤ D*Real.exp (ρ*u)/2 + (D+A*(1/2:ℝ)^k)*Real.exp (ρ*u)/2 := add_le_add hinit hhalf
          _ = _ := by rw [pow_succ]; ring
    have hlim : Tendsto (fun k => (D+A*(1/2:ℝ)^k)*Real.exp (ρ*t)) atTop (𝓝 (D*Real.exp (ρ*t))) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds.add (hp.const_mul A)).mul_const (Real.exp (ρ*t))
    exact ge_of_tendsto' hlim fun k => hgeo k j t ht
  intro T t ht
  have hi i : Integrable (fun ω => (X t ω i-Y t ω i)^2) P :=
    (((hX2 t).eval i).sub ((hY2 t).eval i)).integrable_sq
  calc
    _ ≤ ∫ ω, ∑ i, (X t ω i-Y t ω i)^2 ∂P := by
      apply integral_mono ((hX2 t).sub (hY2 t)).norm.integrable_sq (integrable_finsetSum _ fun i _ => hi i)
      intro ω
      exact finite_pi_norm_sq_le_sum_sq n (X t ω-Y t ω)
    _ = ∑ i, ∫ ω, (X t ω i-Y t ω i)^2 ∂P := integral_finsetSum _ fun i _ => hi i
    _ ≤ ∑ _i : Fin n, 4*‖x₀-y₀‖^2*Real.exp (finiteDriverPicardRate n m 0 0 Lb Lσ T*t) :=
      Finset.sum_le_sum fun i _ => hcoordinate T i t ht
    _ = _ := by simp; ring

end MatrixBougerol.GeneralSDEInitialStability
