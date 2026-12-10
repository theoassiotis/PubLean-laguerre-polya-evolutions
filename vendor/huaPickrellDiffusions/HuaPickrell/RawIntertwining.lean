module

public import HuaPickrell.Prerequisites
public import HuaPickrell.VandermondeLink
public import InterlacingDiffusions.Analysis.BrownianBlockIntertwining
public import InterlacingDiffusions.Analysis.BrownianBlockProjection
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The two integrations of the block determinant in §8. The finite block algebra
is imported from the bundled InterlacingDiffusions library. Scalar analytic endpoint identities,
integrability, duality and speed reversal remain explicit arguments. 
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped ENNReal Topology

namespace HuaPickrell
namespace RawIntertwining

set_option backward.isDefEq.respectTransparency false

/-- Scalar endpoint identities at one fixed positive time. `c` is the negative
start derivative of `p`; `r` is the negative start derivative of its CDF. -/
structure EndpointInput (p F c r : ℝ → ℝ → ℝ) : Prop where
  integrable_p : ∀ a, Integrable (p a) volume
  integrable_c_target : ∀ a, Integrable (c a) volume
  integrable_c_source : ∀ u a b, IntegrableOn (fun y => c y u) (Icc a b) volume
  integrable_r_source : ∀ z a b, IntegrableOn (fun y => r y z) (Icc a b) volume
  integral_p : ∀ a, (∫ u, p a u) = 1
  integral_p_left : ∀ a b, (∫ u in Iic b, p a u) = F a b
  integral_p_right : ∀ a b, (∫ u in Ici b, p a u) = 1 - F a b
  integral_p_middle : ∀ a b d, b ≤ d → (∫ u in Icc b d, p a u) = F a d - F a b
  integral_c : ∀ a, (∫ u, c a u) = 0
  integral_c_left : ∀ a b, (∫ u in Iic b, c a u) = r a b
  integral_c_right : ∀ a b, (∫ u in Ici b, c a u) = -r a b
  integral_c_middle : ∀ a b d, b ≤ d → (∫ u in Icc b d, c a u) = r a d - r a b
  integral_c_source : ∀ u a b, a ≤ b →
    (∫ y in Icc a b, c y u) = p a u - p b u
  integral_r_source : ∀ z a b, a ≤ b →
    (∫ y in Icc a b, r y z) = F a z - F b z

/-- The block after scaling the initial lower rows and terminal lower columns.
This retains precisely the A, B, C and D blocks used in §8. -/
noncomputable def normalizedBlock {n : ℕ} (p F c r : ℝ → ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) : ℝ :=
  (Matrix.fromBlocks (Matrix.of (fun i j => p (x i) (xp j)))
    (Matrix.of (fun i j => F (x i) (z j)) - InterlacingDiffusions.interlacingStep n)
    (Matrix.of (fun i j => c (y i) (xp j)))
    (Matrix.of (fun i j => r (y i) (z j)))).det

/- The row integration is the transpose analogue of the imported column integration.
The determinant expansion is the same finite-product Fubini proof as the private
row helper in Analysis.BrownianBlockIntertwining at the pinned revision above. -/
private theorem integral_det_fromRows_pi {m n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)]
    (f : Fin n → (Fin m ⊕ Fin n) → ℝ → ℝ)
    (R : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ y : Fin n → ℝ,
      (Matrix.fromRows R (Matrix.of (fun i j => f i j (y i)))).det ∂Measure.pi μ) =
      (Matrix.fromRows R (Matrix.of (fun i j => ∫ u, f i j u ∂μ i))).det := by
  have hexpand (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
      M.det = ∑ σ : Equiv.Perm (Fin m ⊕ Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp_rw [hexpand, Fintype.prod_sum_type]
  simp only [Matrix.fromRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [integral_finsetSum _ (fun σ _ =>
    ((Integrable.fintype_prod (fun i => hf i (σ (Sum.inr i)))).const_mul _).const_mul _)]
  simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]

private def initialRows {n : ℕ} (p F : ℝ → ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromCols (Matrix.of (fun i j => p (x i) (xp j)))
    (Matrix.of (fun i j => F (x i) (z j)) - InterlacingDiffusions.interlacingStep n)

private def initialFunction {n : ℕ} (c r : ℝ → ℝ → ℝ)
    (xp : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    Fin n → (Fin (n + 1) ⊕ Fin n) → ℝ → ℝ := fun _ =>
  Sum.elim (fun j a => c a (xp j)) (fun j a => r a (z j))

private theorem normalizedBlock_eq_rows {n : ℕ} (p F c r : ℝ → ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    normalizedBlock p F c r x xp y z =
      (Matrix.fromRows (initialRows p F x xp z)
        (Matrix.of (fun i j => initialFunction c r xp z i j (y i)))).det := by
  unfold normalizedBlock
  congr 1
  ext i j
  cases i <;> cases j <;> rfl

/-- The first §8 integration: the initial lower row disappears from the signed block. -/
theorem integral_normalizedBlock_initial {n : ℕ} {p F c r : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r) (x xp : Fin (n + 1) → ℝ)
    (z : Fin n → ℝ) (hx : Monotone x) :
    (∫ y : Fin n → ℝ in InterlacingDiffusions.fibre x,
      normalizedBlock p F c r x xp y z) =
      InterlacingDiffusions.determinantKernel p x xp := by
  simp_rw [normalizedBlock_eq_rows]
  unfold InterlacingDiffusions.fibre
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  have hf (i : Fin n) (j : Fin (n + 1) ⊕ Fin n) :
      Integrable (initialFunction c r xp z i j)
        (volume.restrict (Icc (InterlacingDiffusions.lower x i)
          (InterlacingDiffusions.upper x i))) := by
    cases j with
    | inl j => exact h.integrable_c_source (xp j) _ _
    | inr j => exact h.integrable_r_source (z j) _ _
  rw [integral_det_fromRows_pi _ _ _ hf]
  have hbottom : Matrix.of (fun i j => ∫ a in
      Icc (InterlacingDiffusions.lower x i) (InterlacingDiffusions.upper x i),
      initialFunction c r xp z i j a) =
      Matrix.fromCols
        (Matrix.of (fun (i : Fin n) (j : Fin (n + 1)) =>
          p (x i.castSucc) (xp j) - p (x i.succ) (xp j)))
        (Matrix.of (fun i j : Fin n => F (x i.castSucc) (z j) - F (x i.succ) (z j))) := by
    ext i j
    cases j with
    | inl j => exact h.integral_c_source (xp j) _ _ (hx i.castSucc_lt_succ.le)
    | inr j => exact h.integral_r_source (z j) _ _ (hx i.castSucc_lt_succ.le)
  rw [hbottom, initialRows, Matrix.fromRows_fromCols_eq_fromBlocks]
  exact InterlacingDiffusions.det_integrated_initialY_block _ _

/- Endpoint decomposition of the inverse fibre, adapted verbatim at the scalar
level from the pinned BrownianBlockProjection proof. -/
private theorem inverse_interval_integral {n : ℕ} (z : Fin n → ℝ) (hz : Monotone z)
    (f G : ℝ → ℝ) (a : ℝ) (hfull : (∫ u, f u) = a)
    (hleft : ∀ b, (∫ u in Iic b, f u) = G b)
    (hright : ∀ b, (∫ u in Ici b, f u) = a - G b)
    (hmid : ∀ b d, b ≤ d → (∫ u in Icc b d, f u) = G d - G b)
    (j : Fin (n + 1)) :
    (∫ u in InterlacingDiffusions.inverseFibreInterval z j, f u) =
      InterlacingDiffusions.columnDifferences
        (Matrix.of (fun _ : Unit => Fin.snoc (fun k => G (z k)) a)) () j := by
  cases n with
  | zero =>
    have hj : j = 0 := by apply Fin.ext; have := j.isLt; omega
    subst j
    rw [InterlacingDiffusions.inverseFibreInterval_zero]
    simp [InterlacingDiffusions.columnDifferences, hfull]
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 by rfl, Fin.snoc_last]
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [InterlacingDiffusions.inverseFibreInterval_first, hleft]
      simp [InterlacingDiffusions.columnDifferences]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [show (Fin.last n).succ = Fin.last (n + 1) by rfl,
          InterlacingDiffusions.inverseFibreInterval_last, hright]
        simp [InterlacingDiffusions.columnDifferences]
      · rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl,
          InterlacingDiffusions.inverseFibreInterval_middle, hmid _ _ (hz k.castSucc_lt_succ.le)]
        simp [InterlacingDiffusions.columnDifferences]
        rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl, Fin.snoc_castSucc]

private def terminalFunction {n : ℕ} (p c : ℝ → ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    (Fin (n + 1) ⊕ Fin n) → Fin (n + 1) → ℝ → ℝ :=
  Sum.elim (fun i _ u => p (x i) u) (fun i _ u => c (y i) u)

private def terminalColumns {n : ℕ} (F r : ℝ → ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows (Matrix.of (fun i j => F (x i) (z j)) - InterlacingDiffusions.interlacingStep n)
    (Matrix.of (fun i j => r (y i) (z j)))

private theorem normalizedBlock_eq_cols {n : ℕ} (p F c r : ℝ → ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    normalizedBlock p F c r x xp y z =
      (Matrix.fromCols (Matrix.of (fun i j => terminalFunction p c x y i j (xp j)))
        (terminalColumns F r x y z)).det := by
  unfold normalizedBlock
  congr 1
  ext i j
  cases i <;> cases j <;> rfl

/-- The second §8 integration: terminal upper coordinates disappear from the signed block. -/
theorem integral_normalizedBlock_terminal {n : ℕ} {p F c r : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r) (x : Fin (n + 1) → ℝ)
    (y z : Fin n → ℝ) (hz : Monotone z) :
    (∫ xp : Fin (n + 1) → ℝ in InterlacingDiffusions.inverseFibre z,
      normalizedBlock p F c r x xp y z) =
      InterlacingDiffusions.determinantKernel r y z := by
  simp_rw [normalizedBlock_eq_cols]
  rw [InterlacingDiffusions.inverseFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  have hf (i : Fin (n + 1) ⊕ Fin n) (j : Fin (n + 1)) :
      Integrable (terminalFunction p c x y i j)
        (volume.restrict (InterlacingDiffusions.inverseFibreInterval z j)) := by
    cases i with
    | inl i => exact (h.integrable_p (x i)).restrict
    | inr i => exact (h.integrable_c_target (y i)).restrict
  rw [InterlacingDiffusions.integral_det_fromCols_pi _ _ _ hf]
  have hleft : Matrix.of (fun i j => ∫ u in InterlacingDiffusions.inverseFibreInterval z j,
      terminalFunction p c x y i j u) =
      Matrix.fromRows
        (InterlacingDiffusions.columnDifferences
          (Matrix.of (fun i => Fin.snoc (fun j => F (x i) (z j)) 1)))
        (InterlacingDiffusions.columnDifferences
          (Matrix.of (fun i => Fin.snoc (fun j => r (y i) (z j)) 0))) := by
    ext i j
    cases i with
    | inl i =>
      exact inverse_interval_integral z hz (p (x i)) (F (x i)) 1
        (h.integral_p (x i)) (h.integral_p_left (x i)) (h.integral_p_right (x i))
        (h.integral_p_middle (x i)) j
    | inr i =>
      exact inverse_interval_integral z hz (c (y i)) (r (y i)) 0
        (h.integral_c (y i)) (h.integral_c_left (y i))
        (fun b => by simpa only [zero_sub] using h.integral_c_right (y i) b)
        (h.integral_c_middle (y i)) j
  rw [hleft, terminalColumns, Matrix.fromCols_fromRows_eq_fromBlocks]
  exact InterlacingDiffusions.det_integrated_brownian_block _ _

/-- The analytic Fubini obligation is stated for the literal signed block, rather
than postulating either of the resulting intertwining integrals. -/
def BlockIntegrable {n : ℕ} (p F c r : ℝ → ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) : Prop :=
  Integrable (fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
    normalizedBlock p F c r x v.2 v.1 z)
    ((volume.restrict (InterlacingDiffusions.fibre x)).prod
      (volume.restrict (InterlacingDiffusions.inverseFibre z)))

theorem integrable_determinant_initial {n : ℕ} {p F c r : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r) {x : Fin (n + 1) → ℝ} {z : Fin n → ℝ}
    (hx : Monotone x) (hi : BlockIntegrable p F c r x z) :
    IntegrableOn (fun xp => InterlacingDiffusions.determinantKernel p x xp)
      (InterlacingDiffusions.inverseFibre z) volume := by
  exact hi.integral_prod_right.congr (Filter.Eventually.of_forall fun xp =>
    integral_normalizedBlock_initial h x xp z hx)

theorem integrable_determinant_terminal {n : ℕ} {p F c r : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r) {x : Fin (n + 1) → ℝ} {z : Fin n → ℝ}
    (hz : Monotone z) (hi : BlockIntegrable p F c r x z) :
    IntegrableOn (fun y => InterlacingDiffusions.determinantKernel r y z)
      (InterlacingDiffusions.fibre x) volume := by
  exact hi.integral_prod_left.congr (Filter.Eventually.of_forall fun y =>
    integral_normalizedBlock_terminal h x y z hz)

/-- Fubini connects the two explicit block projections in the order used in §8. -/
theorem integral_raw_intertwining {n : ℕ} {p F c r : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r) (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ)
    (hx : Monotone x) (hz : Monotone z) (hi : BlockIntegrable p F c r x z) :
    (∫ xp in InterlacingDiffusions.inverseFibre z,
      InterlacingDiffusions.determinantKernel p x xp) =
      ∫ y in InterlacingDiffusions.fibre x, InterlacingDiffusions.determinantKernel r y z := by
  calc
    _ = ∫ xp in InterlacingDiffusions.inverseFibre z,
        ∫ y in InterlacingDiffusions.fibre x, normalizedBlock p F c r x xp y z := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun xp =>
        (integral_normalizedBlock_initial h x xp z hx).symm
    _ = ∫ y in InterlacingDiffusions.fibre x,
        ∫ xp in InterlacingDiffusions.inverseFibre z, normalizedBlock p F c r x xp y z :=
      (integral_integral_swap (f := fun y xp => normalizedBlock p F c r x xp y z)
        (μ := volume.restrict (InterlacingDiffusions.fibre x))
        (ν := volume.restrict (InterlacingDiffusions.inverseFibre z)) hi).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
      integral_normalizedBlock_terminal h x y z hz)

noncomputable def productWeight {n : ℕ} (m : ℝ → ℝ) (y : Fin n → ℝ) : ℝ := ∏ i, m (y i)

/-- Dual speed reversal transports the normalized D determinant to the original one. -/
theorem determinant_speed_reversal {n : ℕ} {q r : ℝ → ℝ → ℝ} (m : ℝ → ℝ)
    (hrev : ∀ a b, m b * r a b = m a * q a b) (y z : Fin n → ℝ) :
    productWeight m z * InterlacingDiffusions.determinantKernel r y z =
      productWeight m y * InterlacingDiffusions.determinantKernel q y z := by
  have hm : (Matrix.of (fun i j : Fin n => m (z j) * r (y i) (z j))) =
      Matrix.of (fun i j : Fin n => m (y i) * q (y i) (z j)) := by
    ext i j
    exact hrev _ _
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul_column, Matrix.det_mul_row] at hd
  exact hd

theorem integral_weighted_raw_intertwining {n : ℕ} {p F c r q : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r) (m : ℝ → ℝ)
    (hrev : ∀ a b, m b * r a b = m a * q a b)
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ)
    (hx : Monotone x) (hz : Monotone z) (hi : BlockIntegrable p F c r x z) :
    (∫ xp in InterlacingDiffusions.inverseFibre z,
      productWeight m z * InterlacingDiffusions.determinantKernel p x xp) =
      ∫ y in InterlacingDiffusions.fibre x,
        productWeight m y * InterlacingDiffusions.determinantKernel q y z := by
  rw [integral_const_mul, integral_raw_intertwining h x z hx hz hi, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    determinant_speed_reversal m hrev y z)

theorem integrable_weighted_determinant_terminal {n : ℕ} {p F c r q : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r) (m : ℝ → ℝ)
    (hrev : ∀ a b, m b * r a b = m a * q a b)
    {x : Fin (n + 1) → ℝ} {z : Fin n → ℝ}
    (hz : Monotone z) (hi : BlockIntegrable p F c r x z) :
    IntegrableOn (fun y => productWeight m y * InterlacingDiffusions.determinantKernel q y z)
      (InterlacingDiffusions.fibre x) volume := by
  exact ((integrable_determinant_terminal h hz hi).const_mul (productWeight m z)).congr
    (Filter.Eventually.of_forall fun y => determinant_speed_reversal m hrev y z)

private theorem monotone_of_mem_inverseFibre {n : ℕ} (z : Fin n → ℝ)
    {xp : Fin (n + 1) → ℝ} (hxp : xp ∈ InterlacingDiffusions.inverseFibre z) : Monotone xp := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact (hxp i).1.trans (hxp i).2

/-- Transport of a fibre integral to the project's closed chamber measure. -/
theorem lintegral_chamber_indicator {k : ℕ} (S : Set (Fin k → ℝ))
    (hS : MeasurableSet S) (hmon : ∀ y ∈ S, Monotone y)
    (f : (Fin k → ℝ) → ℝ≥0∞) :
    (∫⁻ y : Chamber k, S.indicator f y.val ∂chamberVolume k) = ∫⁻ y in S, f y := by
  have hpre : MeasurableSet ((Subtype.val : Chamber k → Fin k → ℝ) ⁻¹' S) :=
    hS.preimage (measurableEmbedding_chamber_val k).measurable
  have himage : (Subtype.val : Chamber k → Fin k → ℝ) ''
      ((Subtype.val : Chamber k → Fin k → ℝ) ⁻¹' S) = S := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hy
      exact ⟨⟨y, hmon y hy⟩, hy, rfl⟩
  have hind : (fun y : Chamber k => S.indicator f y.val) =
      (((Subtype.val : Chamber k → Fin k → ℝ) ⁻¹' S).indicator (fun y => f y.val)) := by
    funext y
    rfl
  rw [hind, lintegral_indicator hpre]
  exact (setLIntegral_subtype (chamber_measurable k) _ f).trans
    (congrArg (fun T : Set (Fin k → ℝ) => ∫⁻ y in T, f y) himage)

/-- The exact ENNReal chamber identity at a fixed time. Both integrals are finite
before the conversion from signed real integrals to nonnegative integrals. -/
theorem weighted_chamber_identity {n : ℕ} (s : ℂ) {p F c r q : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r)
    (hrev : ∀ a b, dualSpeed s (n + 1) b * r a b = dualSpeed s (n + 1) a * q a b)
    (x : Chamber (n + 1)) (z : Chamber n)
    (hi : BlockIntegrable p F c r x.val z.val)
    (hp : ∀ xp ∈ InterlacingDiffusions.inverseFibre z.val,
      0 ≤ InterlacingDiffusions.determinantKernel p x.val xp)
    (hq : ∀ y ∈ InterlacingDiffusions.fibre x.val,
      0 ≤ InterlacingDiffusions.determinantKernel q y z.val) :
    (∫⁻ xp : Chamber (n + 1), ENNReal.ofReal
      (InterlacingDiffusions.determinantKernel p x.val xp.val * weightedLinkDensity s xp z)
      ∂chamberVolume (n + 1)) =
    ∫⁻ y : Chamber n, ENNReal.ofReal
      (weightedLinkDensity s x y * InterlacingDiffusions.determinantKernel q y.val z.val)
      ∂chamberVolume n := by
  let m := dualSpeed s (n + 1)
  have hmp (y : Fin n → ℝ) : 0 ≤ productWeight m y :=
    Finset.prod_nonneg fun i _ => (dualSpeed_pos s (n + 1) (y i)).le
  have hupper (xp : Chamber (n + 1)) : ENNReal.ofReal
      (InterlacingDiffusions.determinantKernel p x.val xp.val * weightedLinkDensity s xp z) =
      (InterlacingDiffusions.inverseFibre z.val).indicator (fun v => ENNReal.ofReal
        (productWeight m z.val * InterlacingDiffusions.determinantKernel p x.val v)) xp.val := by
    classical
    by_cases hi : Interlaces xp z
    · have hf : xp.val ∈ InterlacingDiffusions.inverseFibre z.val := hi
      simp only [weightedLinkDensity, ite_eq_left hi, Set.indicator_of_mem hf, productWeight, m]
      rw [mul_comm]
    · have hf : xp.val ∉ InterlacingDiffusions.inverseFibre z.val := hi
      simp only [weightedLinkDensity, ite_eq_right hi, Set.indicator_of_notMem hf, mul_zero,
        ENNReal.ofReal_zero]
  have hlower (y : Chamber n) : ENNReal.ofReal
      (weightedLinkDensity s x y * InterlacingDiffusions.determinantKernel q y.val z.val) =
      (InterlacingDiffusions.fibre x.val).indicator (fun v => ENNReal.ofReal
        (productWeight m v * InterlacingDiffusions.determinantKernel q v z.val)) y.val := by
    classical
    by_cases hi : Interlaces x y
    · have hf : y.val ∈ InterlacingDiffusions.fibre x.val := InterlacingDiffusions.mem_fibre_iff.mpr hi
      simp only [weightedLinkDensity, ite_eq_left hi, Set.indicator_of_mem hf, productWeight, m]
    · have hf : y.val ∉ InterlacingDiffusions.fibre x.val :=
        fun hf => hi (InterlacingDiffusions.mem_fibre_iff.mp hf)
      simp only [weightedLinkDensity, ite_eq_right hi, Set.indicator_of_notMem hf, zero_mul,
        ENNReal.ofReal_zero]
  simp_rw [hupper, hlower]
  rw [lintegral_chamber_indicator _ (InterlacingDiffusions.measurableSet_inverseFibre z.val)
      (fun v hv => monotone_of_mem_inverseFibre z.val hv),
    lintegral_chamber_indicator _ (InterlacingDiffusions.measurableSet_fibre x.val)
      (fun v hv => InterlacingDiffusions.monotone_of_mem_fibre x.property hv)]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_determinant_initial h x.property hi).const_mul (productWeight m z.val)),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_weighted_determinant_terminal h m hrev z.property hi),
    integral_weighted_raw_intertwining h m hrev x.val z.val x.property z.property hi]
  · filter_upwards [ae_restrict_mem (InterlacingDiffusions.measurableSet_fibre x.val)] with y hy
    exact mul_nonneg (hmp y) (hq y hy)
  · filter_upwards [ae_restrict_mem (InterlacingDiffusions.measurableSet_inverseFibre z.val)] with xp hxp
    exact mul_nonneg (hmp z.val) (hp xp hxp)

theorem lintegral_chamber_indicator_lt_top {k : ℕ} (S : Set (Fin k → ℝ))
    (hS : MeasurableSet S) (hmon : ∀ y ∈ S, Monotone y)
    (f : (Fin k → ℝ) → ℝ) (hf : IntegrableOn f S volume) :
    (∫⁻ y : Chamber k, S.indicator (fun v => ENNReal.ofReal (f v)) y.val
      ∂chamberVolume k) < ⊤ := by
  rw [lintegral_chamber_indicator S hS hmon]
  exact (lintegral_ofReal_le_lintegral_enorm f).trans_lt hf.hasFiniteIntegral

/-- Both exact chamber integrals in (13) are finite before any nonnegative-integral
identity is invoked. This conclusion needs no determinant positivity. -/
theorem weighted_chamber_integrals_lt_top {n : ℕ} (s : ℂ) {p F c r q : ℝ → ℝ → ℝ}
    (h : EndpointInput p F c r)
    (hrev : ∀ a b, dualSpeed s (n + 1) b * r a b = dualSpeed s (n + 1) a * q a b)
    (x : Chamber (n + 1)) (z : Chamber n)
    (hi : BlockIntegrable p F c r x.val z.val) :
    (∫⁻ xp : Chamber (n + 1), ENNReal.ofReal
      (InterlacingDiffusions.determinantKernel p x.val xp.val * weightedLinkDensity s xp z)
      ∂chamberVolume (n + 1)) < ⊤ ∧
    (∫⁻ y : Chamber n, ENNReal.ofReal
      (weightedLinkDensity s x y * InterlacingDiffusions.determinantKernel q y.val z.val)
      ∂chamberVolume n) < ⊤ := by
  let m := dualSpeed s (n + 1)
  have hupper (xp : Chamber (n + 1)) : ENNReal.ofReal
      (InterlacingDiffusions.determinantKernel p x.val xp.val * weightedLinkDensity s xp z) =
      (InterlacingDiffusions.inverseFibre z.val).indicator (fun v => ENNReal.ofReal
        (productWeight m z.val * InterlacingDiffusions.determinantKernel p x.val v)) xp.val := by
    classical
    by_cases hi : Interlaces xp z
    · have hf : xp.val ∈ InterlacingDiffusions.inverseFibre z.val := hi
      simp only [weightedLinkDensity, ite_eq_left hi, Set.indicator_of_mem hf, productWeight, m]
      rw [mul_comm]
    · have hf : xp.val ∉ InterlacingDiffusions.inverseFibre z.val := hi
      simp only [weightedLinkDensity, ite_eq_right hi, Set.indicator_of_notMem hf, mul_zero,
        ENNReal.ofReal_zero]
  have hlower (y : Chamber n) : ENNReal.ofReal
      (weightedLinkDensity s x y * InterlacingDiffusions.determinantKernel q y.val z.val) =
      (InterlacingDiffusions.fibre x.val).indicator (fun v => ENNReal.ofReal
        (productWeight m v * InterlacingDiffusions.determinantKernel q v z.val)) y.val := by
    classical
    by_cases hi : Interlaces x y
    · have hf : y.val ∈ InterlacingDiffusions.fibre x.val := InterlacingDiffusions.mem_fibre_iff.mpr hi
      simp only [weightedLinkDensity, ite_eq_left hi, Set.indicator_of_mem hf, productWeight, m]
    · have hf : y.val ∉ InterlacingDiffusions.fibre x.val :=
        fun hf => hi (InterlacingDiffusions.mem_fibre_iff.mp hf)
      simp only [weightedLinkDensity, ite_eq_right hi, Set.indicator_of_notMem hf, zero_mul,
        ENNReal.ofReal_zero]
  simp_rw [hupper, hlower]
  exact ⟨lintegral_chamber_indicator_lt_top _
      (InterlacingDiffusions.measurableSet_inverseFibre z.val)
      (fun v hv => monotone_of_mem_inverseFibre z.val hv) _
      ((integrable_determinant_initial h x.property hi).const_mul (productWeight m z.val)),
    lintegral_chamber_indicator_lt_top _ (InterlacingDiffusions.measurableSet_fibre x.val)
      (fun v hv => InterlacingDiffusions.monotone_of_mem_fibre x.property hv) _
      (integrable_weighted_determinant_terminal h m hrev z.property hi)⟩

noncomputable def negativeStartDerivative (f : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  -deriv (fun u => f u b) a

/-- Continuous integrable scalar densities have the expected derivative of their tail CDF. -/
theorem hasDerivAt_tail_integral {f : ℝ → ℝ} (hf : Integrable f volume)
    (hc : Continuous f) (a : ℝ) :
    HasDerivAt (fun v => ∫ u in Ici v, f u) (-f a) a := by
  have hdiff (v : ℝ) : (∫ u in Ici v, f u) =
      (∫ u in Ici (0 : ℝ), f u) - ∫ u in (0 : ℝ)..v, f u := by
    have hsub := intervalIntegral.integral_Ici_sub_Ici'
      (a := (0 : ℝ)) (b := v) (hf.integrableOn) (hf.integrableOn)
    linarith
  have heq : (fun v => ∫ u in Ici v, f u) =
      (fun v => (∫ u in Ici (0 : ℝ), f u) - ∫ u in (0 : ℝ)..v, f u) := funext hdiff
  rw [heq]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (a := (0 : ℝ)) (b := a))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [zero_sub, Pi.sub_apply] using!
    (hasDerivAt_const a (∫ u in Ici (0 : ℝ), f u)).sub hd

/-- Differentiating the scalar Siegmund CDF duality identifies the D entry. -/
theorem negativeStartDerivative_cdf_of_duality (F q : ℝ → ℝ → ℝ)
    (hdual : ∀ a b, F a b = ∫ u in Ici a, q b u)
    (htail : ∀ a b, HasDerivAt (fun v => ∫ u in Ici v, q b u) (-q b a) a)
    (a b : ℝ) : negativeStartDerivative F a b = q b a := by
  have heq : (fun u => F u b) = (fun u => ∫ v in Ici u, q b v) :=
    funext (fun u => hdual u b)
  rw [negativeStartDerivative, heq, (htail a b).deriv, neg_neg]

/-- The literal source block and its normalized version differ only by the
initial and terminal lower speed products. -/
theorem weighted_block_eq_normalized {n : ℕ} (p F q : ℝ → ℝ → ℝ) (m : ℝ → ℝ)
    (hm : ∀ a, m a ≠ 0)
    (hrev : ∀ a b, m b * negativeStartDerivative F a b = m a * q a b)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    productWeight m y * InterlacingDiffusions.BlockFormula.unequalDensity p F q m x xp y z =
      productWeight m z * normalizedBlock p F
        (negativeStartDerivative p) (negativeStartDerivative F) x xp y z := by
  let M := Matrix.fromBlocks (InterlacingDiffusions.BlockFormula.A p x xp)
    (InterlacingDiffusions.BlockFormula.BUnequal F m x z)
    (InterlacingDiffusions.BlockFormula.C p m y xp)
    (InterlacingDiffusions.BlockFormula.D q y z)
  let N := Matrix.fromBlocks (Matrix.of (fun i j => p (x i) (xp j)))
    (Matrix.of (fun i j => F (x i) (z j)) - InterlacingDiffusions.interlacingStep n)
    (Matrix.of (fun i j => negativeStartDerivative p (y i) (xp j)))
    (Matrix.of (fun i j => negativeStartDerivative F (y i) (z j)))
  let a : Fin (n + 1) ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun i => m (y i))
  let b : Fin (n + 1) ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun j => m (z j))
  have hscale : (Matrix.of (fun i j => a i * M i j)) =
      Matrix.of (fun i j => b j * N i j) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        simp [a, b, M, N, InterlacingDiffusions.BlockFormula.BUnequal,
          InterlacingDiffusions.interlacingStep]
    | inr i =>
      cases j with
      | inl j =>
        change m (y i) * (-(m (y i))⁻¹ * deriv (fun u => p u (xp j)) (y i)) =
          1 * negativeStartDerivative p (y i) (xp j)
        rw [negativeStartDerivative]
        field_simp [hm (y i)]
      | inr j => exact (hrev (y i) (z j)).symm
  have hd := congrArg Matrix.det hscale
  rw [Matrix.det_mul_row, Matrix.det_mul_column] at hd
  change (∏ i, m (y i)) * M.det = (∏ j, m (z j)) * N.det
  simpa only [a, b, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const_one, one_mul] using hd

/-- Relation (13) from scalar endpoint identities, scalar CDF duality and its
differentiation, dual speed reversal, determinant positivity, and the explicit
signed-block Fubini integrability obligation. -/
theorem weightedIntertwining_of_scalar_endpoints {n : ℕ} (s : ℂ)
    (p q : TransitionDensity) (F : Time → ℝ → ℝ → ℝ)
    (hE : ∀ t : Time, 0 < t → EndpointInput (p t) (F t)
      (negativeStartDerivative (p t)) (negativeStartDerivative (F t)))
    (hdual : ∀ t : Time, 0 < t → ∀ a b, F t a b = ∫ u in Ici a, q t b u)
    (htail : ∀ t : Time, 0 < t → ∀ a b,
      HasDerivAt (fun v => ∫ u in Ici v, q t b u) (-q t b a) a)
    (hrev : ∀ t : Time, 0 < t → ∀ a b,
      q t b a * dualSpeed s (n + 1) b = q t a b * dualSpeed s (n + 1) a)
    (hblock : ∀ t : Time, 0 < t → ∀ x : Chamber (n + 1), Strict x →
      ∀ z : Chamber n, Strict z → BlockIntegrable (p t) (F t)
        (negativeStartDerivative (p t)) (negativeStartDerivative (F t)) x.val z.val)
    (hp : ∀ t : Time, 0 < t → ∀ x : Chamber (n + 1), Strict x →
      ∀ xp : Fin (n + 1) → ℝ, Monotone xp →
        0 ≤ InterlacingDiffusions.determinantKernel (p t) x.val xp)
    (hq : ∀ t : Time, 0 < t → ∀ z : Chamber n, Strict z →
      ∀ y : Fin n → ℝ, Monotone y →
        0 ≤ InterlacingDiffusions.determinantKernel (q t) y z.val) :
    WeightedIntertwining (n := n) s p q := by
  intro t ht x hx z hz
  have hspeed (a b : ℝ) : dualSpeed s (n + 1) b * negativeStartDerivative (F t) a b =
      dualSpeed s (n + 1) a * q t a b := by
    rw [negativeStartDerivative_cdf_of_duality (F t) (q t) (hdual t ht) (htail t ht)]
    nlinarith [hrev t ht a b]
  exact weighted_chamber_identity s (hE t ht) hspeed x z (hblock t ht x hx z hz)
    (fun xp hxp => hp t ht x hx xp (monotone_of_mem_inverseFibre z.val hxp))
    (fun y hy => hq t ht z hz y (InterlacingDiffusions.monotone_of_mem_fibre x.property hy))

/-- The analytic envelope used for the unbounded terminal integration. Only
scalar kernels occur: the negative start derivative has an integrable envelope
uniformly on each compact source interval. -/
structure ScalarEnvelopeInput (p c r : ℝ → ℝ → ℝ) : Prop where
  continuous_p : Continuous (Function.uncurry p)
  continuous_c : Continuous (Function.uncurry c)
  continuous_r : Continuous (Function.uncurry r)
  integrable_p : ∀ a, Integrable (p a) volume
  derivative_envelope : ∀ a b : ℝ, ∃ G : ℝ → ℝ,
    Integrable G volume ∧ (∀ u, 0 ≤ G u) ∧
      ∀ v ∈ Icc a b, ∀ u, ‖c v u‖ ≤ G u

/-- Scalar compact-source envelopes establish absolute integrability of the
literal signed block on the two integration fibres. -/
theorem blockIntegrable_of_scalar_envelope {n : ℕ} {p F c r : ℝ → ℝ → ℝ}
    (h : ScalarEnvelopeInput p c r) (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    BlockIntegrable p F c r x z := by
  classical
  let μ := volume.restrict (InterlacingDiffusions.fibre x)
  let ν := volume.restrict (InterlacingDiffusions.inverseFibre z)
  let : IsFiniteMeasure μ :=
    (isFiniteMeasure_restrict).2 (InterlacingDiffusions.isCompact_fibre x).measure_lt_top.ne
  choose G hGi hG0 hGc using fun i : Fin n => h.derivative_envelope
    (InterlacingDiffusions.lower x i) (InterlacingDiffusions.upper x i)
  let H : ℝ → ℝ := fun u => (∑ i : Fin (n + 1), ‖p (x i) u‖) + ∑ i : Fin n, G i u
  have hH0 (u : ℝ) : 0 ≤ H u :=
    add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun i _ => hG0 i u)
  have hHi : Integrable H volume :=
    (integrable_finsetSum _ (fun i _ => (h.integrable_p (x i)).norm)).add
      (integrable_finsetSum _ (fun i _ => hGi i))
  have hHp (i : Fin (n + 1)) (u : ℝ) : ‖p (x i) u‖ ≤ H u := by
    exact (Finset.single_le_sum (fun j _ => norm_nonneg (p (x j) u)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hG0 j u))
  have hHc (y : Fin n → ℝ) (hy : y ∈ InterlacingDiffusions.fibre x)
      (i : Fin n) (u : ℝ) : ‖c (y i) u‖ ≤ H u := by
    have hyi : y i ∈ Icc (InterlacingDiffusions.lower x i) (InterlacingDiffusions.upper x i) :=
      InterlacingDiffusions.mem_fibre_iff.mp hy i
    exact (hGc i (y i) hyi u).trans
      ((Finset.single_le_sum (fun j _ => hG0 j u) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => norm_nonneg (p (x j) u))))
  have hprodH : Integrable (fun xp : Fin (n + 1) → ℝ => ∏ j, H (xp j)) ν := by
    dsimp [ν]
    rw [InterlacingDiffusions.inverseFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ => hHi.restrict)
  have hTcont : Continuous (fun y : Fin n → ℝ => terminalColumns F r x y z) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    cases i with
    | inl i => exact continuous_const
    | inr i =>
      change Continuous (fun y : Fin n → ℝ => r (y i) (z j))
      exact h.continuous_r.comp (f := fun y : Fin n → ℝ => (y i, z j)) (by fun_prop)
  let Tnorm := fun y : Fin n → ℝ =>
    ∑ i : Fin (n + 1) ⊕ Fin n, ∑ j : Fin n, ‖terminalColumns F r x y z i j‖
  have hTnorm : Continuous Tnorm := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp ((continuous_apply i).comp hTcont)).norm
  obtain ⟨R', hR'⟩ := (InterlacingDiffusions.isCompact_fibre x).exists_bound_of_continuousOn
    hTnorm.continuousOn
  let R := max R' 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR (y : Fin n → ℝ) (hy : y ∈ InterlacingDiffusions.fibre x)
      (i : Fin (n + 1) ⊕ Fin n) (j : Fin n) : ‖terminalColumns F r x y z i j‖ ≤ R :=
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)).trans
        ((le_abs_self (Tnorm y)).trans ((hR' y hy).trans (le_max_left _ _))))
  let M := fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
    Matrix.fromBlocks (Matrix.of (fun i j => p (x i) (v.2 j)))
      (Matrix.of (fun i j => F (x i) (z j)) - InterlacingDiffusions.interlacingStep n)
      (Matrix.of (fun i j => c (v.1 i) (v.2 j)))
      (Matrix.of (fun i j => r (v.1 i) (z j)))
  have hMcont : Continuous M := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change Continuous (fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => p (x i) (v.2 j))
        exact h.continuous_p.comp
          (f := fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => (x i, v.2 j)) (by fun_prop)
      | inr j => exact continuous_const
    | inr i =>
      cases j with
      | inl j =>
        change Continuous (fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => c (v.1 i) (v.2 j))
        exact h.continuous_c.comp
          (f := fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => (v.1 i, v.2 j)) (by fun_prop)
      | inr j =>
        change Continuous (fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => r (v.1 i) (z j))
        exact h.continuous_r.comp
          (f := fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => (v.1 i, z j)) (by fun_prop)
  have hMupper (v : (Fin n → ℝ) × (Fin (n + 1) → ℝ))
      (hv : v.1 ∈ InterlacingDiffusions.fibre x)
      (i : Fin (n + 1) ⊕ Fin n) (j : Fin (n + 1)) :
      ‖M v i (Sum.inl j)‖ ≤ H (v.2 j) := by
    cases i with
    | inl i => exact hHp i _
    | inr i => exact hHc v.1 hv i _
  have hMlower (v : (Fin n → ℝ) × (Fin (n + 1) → ℝ))
      (hv : v.1 ∈ InterlacingDiffusions.fibre x)
      (i : Fin (n + 1) ⊕ Fin n) (j : Fin n) : ‖M v i (Sum.inr j)‖ ≤ R := by
    cases i with
    | inl i => exact hR v.1 hv (Sum.inl i) j
    | inr i => exact hR v.1 hv (Sum.inr i) j
  change Integrable (fun v => (M v).det) (μ.prod ν)
  simp_rw [Matrix.det_apply', Fintype.prod_sum_type]
  apply integrable_finsetSum
  intro σ hσ
  let b := ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ * R ^ n
  have hboundi : Integrable (fun v : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
      b * ∏ j, H (v.2 j)) (μ.prod ν) := (hprodH.comp_snd μ).const_mul b
  apply hboundi.mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_const.mul
    apply Continuous.mul
    · apply continuous_finsetProd
      intro j _
      exact (continuous_apply (Sum.inl j)).comp ((continuous_apply (σ (Sum.inl j))).comp hMcont)
    · apply continuous_finsetProd
      intro j _
      exact (continuous_apply (Sum.inr j)).comp ((continuous_apply (σ (Sum.inr j))).comp hMcont)
  · have hsource : ∀ᵐ v ∂(μ.prod ν), v.1 ∈ InterlacingDiffusions.fibre x := by
      apply (Measure.ae_prod_iff_ae_ae
        ((InterlacingDiffusions.measurableSet_fibre x).preimage measurable_fst)).2
      filter_upwards [ae_restrict_mem (InterlacingDiffusions.measurableSet_fibre x)] with y hy
      exact Filter.Eventually.of_forall (fun _ => hy)
    filter_upwards [hsource] with v hv
    simp only [norm_mul, norm_prod]
    calc
      _ ≤ ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ *
          ((∏ j : Fin (n + 1), H (v.2 j)) * ∏ _j : Fin n, R) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply mul_le_mul
        · exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hMupper v hv _ j)
        · exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hMlower v hv _ j)
        · exact Finset.prod_nonneg (fun j _ => norm_nonneg _)
        · exact Finset.prod_nonneg (fun j _ => hH0 _)
      _ = b * ∏ j, H (v.2 j) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, b]
        ring

/-- Scalar endpoint and compact-source envelope inputs imply the exact raw
intertwining (13). No determinant identity or block integrability is assumed. -/
theorem weightedIntertwining_of_scalar_envelopes {n : ℕ} (s : ℂ)
    (p q : TransitionDensity) (F : Time → ℝ → ℝ → ℝ)
    (hE : ∀ t : Time, 0 < t → EndpointInput (p t) (F t)
      (negativeStartDerivative (p t)) (negativeStartDerivative (F t)))
    (henv : ∀ t : Time, 0 < t → ScalarEnvelopeInput (p t)
      (negativeStartDerivative (p t)) (negativeStartDerivative (F t)))
    (hdual : ∀ t : Time, 0 < t → ∀ a b, F t a b = ∫ u in Ici a, q t b u)
    (hq_integrable : ∀ t : Time, 0 < t → ∀ b, Integrable (q t b) volume)
    (hq_continuous : ∀ t : Time, 0 < t → ∀ b, Continuous (q t b))
    (hrev : ∀ t : Time, 0 < t → ∀ a b,
      q t b a * dualSpeed s (n + 1) b = q t a b * dualSpeed s (n + 1) a)
    (hp : ∀ t : Time, 0 < t → ∀ x : Chamber (n + 1), Strict x →
      ∀ xp : Fin (n + 1) → ℝ, Monotone xp →
        0 ≤ InterlacingDiffusions.determinantKernel (p t) x.val xp)
    (hq : ∀ t : Time, 0 < t → ∀ z : Chamber n, Strict z →
      ∀ y : Fin n → ℝ, Monotone y →
        0 ≤ InterlacingDiffusions.determinantKernel (q t) y z.val) :
    WeightedIntertwining (n := n) s p q :=
  weightedIntertwining_of_scalar_endpoints s p q F hE hdual
    (fun t ht a b => hasDerivAt_tail_integral (hq_integrable t ht b) (hq_continuous t ht b) a) hrev
    (fun t ht x _ z _ => blockIntegrable_of_scalar_envelope (henv t ht) x.val z.val) hp hq

end RawIntertwining
end HuaPickrell
