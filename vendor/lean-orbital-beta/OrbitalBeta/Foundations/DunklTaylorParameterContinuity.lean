module

public import OrbitalBeta.Foundations.DunklTaylorSum
public import OrbitalBeta.Foundations.DunklTaylorDuality
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Continuity in the real spectral parameter of the actual constructed
Taylor coefficients and of the entire Taylor kernel, at fixed nonnegative
coupling. Polynomial spaces are used algebraically only. -/
@[expose] public section
noncomputable section
open MvPolynomial Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Each coefficient of the chosen degree-n representer is itself evaluation
of one fixed polynomial in the spectral parameter. Pairing symmetry and the
actual finite-dimensional representer theorem identify this polynomial. -/
theorem exists_polynomial_dunklTaylorPolynomial_coeff (κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) (d : σ →₀ ℕ) :
    ∃ r : MvPolynomial σ ℝ, r.totalDegree ≤ n ∧
      ∀ a : σ → ℝ, (dunklTaylorPolynomial κ hκ a n).coeff d = eval a r := by
  let L : Module.Dual ℝ (restrictTotalDegree σ ℝ n) :=
    (lcoeff ℝ d).comp (restrictTotalDegree σ ℝ n).subtype
  obtain ⟨r, hr, _⟩ := existsUnique_dunklPairing_representer κ hκ n L
  have hdeg : r.val.totalDegree ≤ n := (mem_restrictTotalDegree σ n r.val).mp r.property
  refine ⟨r.val, hdeg, fun a => ?_⟩
  let q : restrictTotalDegree σ ℝ n := ⟨dunklTaylorPolynomial κ hκ a n,
    (mem_restrictTotalDegree σ n _).mpr (dunklTaylorPolynomial_totalDegree_le κ hκ a n)⟩
  calc
    _ = dunklPairing κ q.val r.val := (hr q).symm
    _ = dunklPairing κ r.val q.val := dunklPairing_symm κ _ _
    _ = _ := dunklPairing_dunklTaylorPolynomial κ hκ a n r.val hdeg

theorem continuous_dunklTaylorPolynomial_coeff (κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) (d : σ →₀ ℕ) :
    Continuous (fun a : σ → ℝ => (dunklTaylorPolynomial κ hκ a n).coeff d) := by
  obtain ⟨r, _, hr⟩ := exists_polynomial_dunklTaylorPolynomial_coeff κ hκ n d
  have heq : (fun a : σ → ℝ => (dunklTaylorPolynomial κ hκ a n).coeff d) =
      fun a => eval a r := funext hr
  rw [heq]
  exact MvPolynomial.continuous_eval r

theorem continuous_dunklHomogeneousTaylor_coeff (κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) (d : σ →₀ ℕ) :
    Continuous (fun a : σ → ℝ => (dunklHomogeneousTaylor κ hκ a n).coeff d) := by
  simp only [dunklHomogeneousTaylor, coeff_homogeneousComponent]
  by_cases hd : d.degree = n
  · simpa only [hd, ite_true] using continuous_dunklTaylorPolynomial_coeff κ hκ n d
  · simp only [hd, ite_false]
    exact continuous_const

/-- A fixed finite exponent box supports every polynomial in a family of
uniformly bounded total degree. Hence coefficient continuity implies joint
continuity of evaluation, without a topology on the polynomial space. -/
theorem continuous_joint_eval₂_of_degree_bound
    (q : (σ → ℝ) → MvPolynomial σ ℝ) (n : ℕ)
    (hdeg : ∀ a, (q a).totalDegree ≤ n)
    (hcoeff : ∀ d, Continuous (fun a => (q a).coeff d)) :
    Continuous (fun p : (σ → ℝ) × (σ → ℂ) => eval₂ (algebraMap ℝ ℂ) p.2 (q p.1)) := by
  classical
  let box : (σ → Fin (n+1)) → (σ →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  let S : Finset (σ →₀ ℕ) := Finset.univ.image box
  have hsupp (a : σ → ℝ) : (q a).support ⊆ S := by
    intro d hd
    have hdi (i : σ) : d i < n+1 :=
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans (hdeg a)))
    refine Finset.mem_image.mpr ⟨(fun i => ⟨d i, hdi i⟩), Finset.mem_univ _, ?_⟩
    ext i
    simp [box]
  have heval (a : σ → ℝ) (z : σ → ℂ) :
      eval₂ (algebraMap ℝ ℂ) z (q a) =
        ∑ d ∈ S, (algebraMap ℝ ℂ ((q a).coeff d))*∏ i : σ, z i ^ d i := by
    rw [eval₂_eq']
    apply Finset.sum_subset (hsupp a)
    intro d _ hd
    have hz : (q a).coeff d = 0 := by simpa only [mem_support_iff, not_not] using hd
    simp [hz]
  simp_rw [heval]
  apply continuous_finsetSum
  intro d _
  apply ((Complex.continuous_ofReal.comp (hcoeff d)).comp continuous_fst).mul
  exact continuous_finsetProd _ (fun i _ => ((continuous_apply i).comp continuous_snd).pow _)

/-- Joint continuity of each actual homogeneous Taylor term in its real
spectral parameter and all complex evaluation coordinates. -/
theorem continuous_joint_dunklHomogeneousTaylorEval (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) :
    Continuous (fun p : (σ → ℝ) × (σ → ℂ) =>
      dunklHomogeneousTaylorEval κ hκ p.1 n p.2) := by
  change Continuous (fun p : (σ → ℝ) × (σ → ℂ) =>
    eval₂ (algebraMap ℝ ℂ) p.2 (dunklHomogeneousTaylor κ hκ p.1 n))
  apply continuous_joint_eval₂_of_degree_bound (fun a => dunklHomogeneousTaylor κ hκ a n) n
  · intro a
    exact (dunklHomogeneousTaylor_isHomogeneous κ hκ a n).totalDegree_le
  · exact continuous_dunklHomogeneousTaylor_coeff κ hκ n

omit [DecidableEq σ] in
theorem continuous_spectralSize : Continuous (spectralSize (σ := σ)) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).abs)

/-- The same factorial majorant works uniformly when the spectral size and
complex argument norm are bounded simultaneously. -/
theorem norm_dunklHomogeneousTaylorEval_le_joint_bound (κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) (A R : ℝ) (_hA : 0 ≤ A) (hR : 0 ≤ R)
    (p : (σ → ℝ) × (σ → ℂ)) (hp : spectralSize p.1 ≤ A ∧ ‖p.2‖ ≤ R) :
    ‖dunklHomogeneousTaylorEval κ hκ p.1 n p.2‖ ≤
      (((2 : ℝ)^Fintype.card σ)*A*R)^n/(n.factorial : ℝ) := by
  apply (norm_dunklHomogeneousTaylorEval_le κ hκ p.1 n R hR p.2
    (fun i => (norm_le_pi_norm p.2 i).trans hp.2)).trans
  have hspec : 0 ≤ spectralSize p.1 := spectralSize_nonneg p.1
  gcongr
  exact hp.1

theorem tendstoUniformlyOn_joint_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ)
    (A R : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun p : (σ → ℝ) × (σ → ℂ) =>
        ∑ n ∈ s, dunklHomogeneousTaylorEval κ hκ p.1 n p.2)
      (fun p => dunklTaylorSum κ hκ p.1 p.2) atTop
      {p | spectralSize p.1 ≤ A ∧ ‖p.2‖ ≤ R} :=
  tendstoUniformlyOn_tsum
    (Real.summable_pow_div_factorial (((2 : ℝ)^Fintype.card σ)*A*R))
    (fun n p hp => norm_dunklHomogeneousTaylorEval_le_joint_bound κ hκ n A R hA hR p hp)

/-- The actual Taylor kernel is jointly continuous in its real spectral
parameter and its complex argument, at each fixed nonnegative coupling. -/
theorem continuous_joint_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) :
    Continuous (fun p : (σ → ℝ) × (σ → ℂ) => dunklTaylorSum κ hκ p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let A := spectralSize p.1+1
  let R := ‖p.2‖+1
  have hA : 0 ≤ A := by dsimp [A]; linarith [spectralSize_nonneg p.1]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : ContinuousOn (fun q : (σ → ℝ) × (σ → ℂ) => dunklTaylorSum κ hκ q.1 q.2)
      {q | spectralSize q.1 ≤ A ∧ ‖q.2‖ ≤ R} := by
    apply continuousOn_tsum
      (fun n => (continuous_joint_dunklHomogeneousTaylorEval κ hκ n).continuousOn)
      (Real.summable_pow_div_factorial (((2 : ℝ)^Fintype.card σ)*A*R))
    intro n q hq
    exact norm_dunklHomogeneousTaylorEval_le_joint_bound κ hκ n A R hA hR q hq
  apply hc.continuousAt
  have hspec : {q : (σ → ℝ) × (σ → ℂ) | spectralSize q.1 < A} ∈ 𝓝 p :=
    (continuous_spectralSize.comp continuous_fst).continuousAt.preimage_mem_nhds
      (gt_mem_nhds (lt_add_one _))
  have hz : {q : (σ → ℝ) × (σ → ℂ) | ‖q.2‖ < R} ∈ 𝓝 p :=
    (continuous_snd.norm).continuousAt.preimage_mem_nhds (gt_mem_nhds (lt_add_one _))
  filter_upwards [hspec, hz] with q hq hqz
  exact ⟨hq.le, hqz.le⟩

/-- In particular the spectral family is continuous even at repeated
spectral coordinates, with the complex argument fixed arbitrarily. -/
theorem continuous_spectral_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (z : σ → ℂ) :
    Continuous (fun a : σ → ℝ => dunklTaylorSum κ hκ a z) := by
  have hp : Continuous (fun a : σ → ℝ => (a,z)) := continuous_id.prodMk continuous_const
  exact Continuous.comp
    (g := fun p : (σ → ℝ) × (σ → ℂ) => dunklTaylorSum κ hκ p.1 p.2)
    (f := fun a : σ → ℝ => (a,z)) (continuous_joint_dunklTaylorSum κ hκ) hp

end OrbitalBeta.Foundations
