module

public import OrbitalBeta.Foundations.OVApproximation
public import OrbitalBeta.Foundations.InfinityUniqueness
public import OrbitalBeta.Foundations.OVElementary
public import OrbitalBeta.Foundations.BoundaryPowerSums
public import Mathlib.Analysis.Polynomial.CauchyBound

/-! Real-rooted coefficient limits used to construct the infinity boundary arrays. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal
namespace OrbitalBeta.Foundations
open Draft

lemma rowPolynomial_isRoot {N : ℕ} (a : Row N) (i : Fin N) :
    (rowPolynomial a).IsRoot (a.val i) := by
  rw [Polynomial.IsRoot.def, rowPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Ordered real rows form a closed image in coefficient coordinates.
Cauchy's root bound supplies compactness; repeated roots are retained. -/
theorem exists_row_of_coefficients_tendsto (N : ℕ) (a : ℕ → Row N) (c : ℕ → ℝ)
    (hc : ∀ k, Tendsto (fun m => rowCoefficients (a m) k) atTop (𝓝 (c k))) :
    ∃ b : Row N, rowCoefficients b = c := by
  have hsum : Tendsto (fun m => ∑ k ∈ Finset.range N, ‖rowCoefficients (a m) k‖) atTop
      (𝓝 (∑ k ∈ Finset.range N, ‖c k‖)) :=
    tendsto_finsetSum _ fun k _ => (hc k).norm
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hsum).bddAbove
  let B : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hcoeff (m k : ℕ) (hk : k < N) : ‖(rowPolynomial (a m)).coeff k‖₊ ≤ B := by
    have hsingle : ‖rowCoefficients (a m) k‖ ≤
        ∑ k ∈ Finset.range N, ‖rowCoefficients (a m) k‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
    have hbound := hsingle.trans ((hC (Set.mem_range_self m)).trans (le_max_left C 0))
    exact_mod_cast hbound
  have hroot (m : ℕ) (i : Fin N) : ‖(a m).val i‖₊ ≤ B + 1 := by
    apply (rowPolynomial_isRoot (a m) i).norm_lt_cauchyBound (rowPolynomial_monic (a m)).ne_zero |>.le.trans
    simp only [Polynomial.cauchyBound, rowPolynomial_natDegree,
      (rowPolynomial_monic (a m)).leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le fun k hk => hcoeff m k (Finset.mem_range.mp hk)) le_rfl
  let K : Set (Row N) := Subtype.val ⁻¹' Icc (fun _ => -((B:ℝ)+1)) (fun _ => (B:ℝ)+1)
  have hK : IsCompact K :=
    (isClosed_row N).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  have hab (m : ℕ) : a m ∈ K := by
    constructor <;> intro i
    · have hi : |(a m).val i| ≤ (B:ℝ)+1 := by exact_mod_cast hroot m i
      exact (abs_le.mp hi).1
    · have hi : |(a m).val i| ≤ (B:ℝ)+1 := by exact_mod_cast hroot m i
      exact (abs_le.mp hi).2
  obtain ⟨b, -, φ, hφ, hb⟩ := hK.tendsto_subseq hab
  refine ⟨b, funext fun k => ?_⟩
  exact tendsto_nhds_unique
    (((continuous_rowCoefficients_eval N k).tendsto b).comp hb)
    ((hc k).comp hφ.tendsto_atTop)

/-- Repeated actual infinity links from a finite upper row. -/
def derivativeDescent (n : ℕ) : (d : ℕ) → Row (n+d+1) → Row (n+1)
  | 0, b => b
  | d+1, b => derivativeDescent n d (derivativeRow (n+d+1) b)

lemma rowPolynomial_derivativeDescent (n d : ℕ) (b : Row (n+d+1)) :
    rowPolynomial (derivativeDescent n d b) =
      Polynomial.C ((Nat.factorial (n+1):ℝ)/(Nat.factorial (n+d+1):ℝ)) *
        Polynomial.derivative^[d] (rowPolynomial b) := by
  induction d with
  | zero => simp only [derivativeDescent, Nat.add_zero, Function.iterate_zero_apply,
      div_self (by positivity : (Nat.factorial (n+1):ℝ) ≠ 0), Polynomial.C_1, one_mul]
  | succ d ih =>
    rw [derivativeDescent, ih, rowPolynomial_derivativeRow,
      Polynomial.iterate_derivative_C_mul, ← mul_assoc, ← Polynomial.C_mul]
    have hf : (Nat.factorial (n+(d+1)+1):ℝ) =
        ((n+d+1+1:ℕ):ℝ)*(Nat.factorial (n+d+1):ℝ) := by
      change (Nat.factorial ((n+d+1)+1):ℝ) = _
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hf]
    have hs : (Nat.factorial (n+1):ℝ) / (Nat.factorial (n+d+1):ℝ) *
        (1 / ((n+d+1+1:ℕ):ℝ)) =
      (Nat.factorial (n+1):ℝ) / (((n+d+1+1:ℕ):ℝ)*(Nat.factorial (n+d+1):ℝ)) := by field_simp
    rw [hs]
    rfl

lemma coeff_derivativeDescent (n d : ℕ) (b : Row (n+d+1)) (k : ℕ) :
    rowCoefficients (derivativeDescent n d b) k =
      ((Nat.factorial (n+1):ℝ)/(Nat.factorial (n+d+1):ℝ)) *
        ((k+d).descFactorial d:ℝ) * rowCoefficients b (k+d) := by
  rw [rowCoefficients, rowPolynomial_derivativeDescent, Polynomial.coeff_C_mul,
    Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  unfold rowCoefficients
  ring

lemma rowCoefficients_eq_normalizedElementary (a : Draft.Array) (n j : ℕ) (hj : j ≤ n+1) :
    rowCoefficients (a n) (n+1-j) =
      (-1:ℝ)^j * normalizedElementary a n j * ((n+1:ℕ):ℝ)^j := by
  rw [normalizedElementary, aeval_esymm_div, aeval_esymm_row a n j hj]
  have hs : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by rw [← mul_pow]; simp
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp
  rw [pow_two, hs, one_mul]
  rfl

lemma coeff_derivativeDescent_normalized (a : Draft.Array) (n d j : ℕ) (hj : j ≤ n+1) :
    rowCoefficients (derivativeDescent n d (a (n+d))) (n+1-j) =
      ((-1:ℝ)^j * normalizedElementary a (n+d) j) * ((n+1).descFactorial j:ℝ) /
        (((n+d+1).descFactorial j:ℝ)/((n+d+1:ℕ):ℝ)^j) := by
  have hidx : n+1-j+d = n+d+1-j := by omega
  rw [coeff_derivativeDescent, hidx,
    rowCoefficients_eq_normalizedElementary a (n+d) j (by omega)]
  have hlow : (Nat.factorial (n+1):ℝ) =
      (Nat.factorial (n+1-j):ℝ) * ((n+1).descFactorial j:ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hj).symm
  have htop : (Nat.factorial (n+d+1):ℝ) =
      (Nat.factorial (n+d+1-j):ℝ) * ((n+d+1).descFactorial j:ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial (by omega : j ≤ n+d+1)).symm
  have hmid : (Nat.factorial (n+d+1-j):ℝ) =
      (Nat.factorial (n+1-j):ℝ) * ((n+d+1-j).descFactorial d:ℝ) := by
    have h := Nat.factorial_mul_descFactorial (by omega : d ≤ n+d+1-j)
    rw [show n+d+1-j-d = n+1-j by omega] at h
    exact_mod_cast h.symm
  rw [hlow, htop, hmid]
  have hfac : (Nat.factorial (n+1-j):ℝ) ≠ 0 := by positivity
  have hdescd : ((n+d+1-j).descFactorial d:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : d ≤ n+d+1-j)).ne'
  have hdescj : ((n+d+1).descFactorial j:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : j ≤ n+d+1)).ne'
  have hN : ((n+d+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

/-- Every fixed normalized derivative polynomial has an ordered real-root limit. -/
theorem exists_row_of_elementary_limits (a : Draft.Array) (E : ℕ → ℝ)
    (hE : ∀ j, Tendsto (fun m => normalizedElementary a m j) atTop (𝓝 (E j))) (n : ℕ) :
    ∃ b : Row (n+1), rowPolynomial b =
      infinityRowPolynomial (fun j => (-1:ℝ)^j * E j) (n+1) := by
  let b : ℕ → Row (n+1) := fun d => derivativeDescent n d (a (n+d))
  let c : ℕ → ℝ := fun j => (-1:ℝ)^j * E j
  have hshift : Tendsto (fun d : ℕ => n+d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m] with d hd
    omega
  have hc (k : ℕ) : Tendsto (fun d => rowCoefficients (b d) k) atTop
      (𝓝 ((infinityRowPolynomial c (n+1)).coeff k)) := by
    by_cases hk : k ≤ n+1
    · by_cases hktop : k = n+1
      · subst k
        simp only [coeff_infinityRowPolynomial_top]
        have he (d : ℕ) : rowCoefficients (b d) (n+1) = 1 := by
          simpa only [rowCoefficients, rowPolynomial_natDegree] using
            (rowPolynomial_monic (b d)).coeff_natDegree
        simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
      · let j := n+1-k
        have hj : 0 < j := by dsimp [j]; omega
        have hjN : j ≤ n+1 := by dsimp [j]; omega
        have hidx : n+1-j = k := by dsimp [j]; omega
        have hfac : (Nat.factorial (n+1):ℝ) =
            (Nat.factorial (n+1-j):ℝ) * ((n+1).descFactorial j:ℝ) := by
          exact_mod_cast (Nat.factorial_mul_descFactorial hjN).symm
        have htarget : (infinityRowPolynomial c (n+1)).coeff k =
            ((-1:ℝ)^j * E j) * ((n+1).descFactorial j:ℝ) := by
          have h := coeff_infinityRowPolynomial_rev c (n+1) j hj hjN
          rw [hidx] at h hfac
          rw [h, hfac]
          dsimp [c]
          field_simp
        rw [htarget]
        have hlim := (((hE j).comp hshift).const_mul ((-1:ℝ)^j)).mul_const
          ((n+1).descFactorial j:ℝ)
        have hratio := (tendsto_descFactorial_div_pow j).comp hshift
        have h := hlim.div hratio (by norm_num : (1:ℝ) ≠ 0)
        have he (d : ℕ) : rowCoefficients (b d) k =
            (((-1:ℝ)^j * normalizedElementary a (n+d) j) * ((n+1).descFactorial j:ℝ)) /
              (((n+d+1).descFactorial j:ℝ)/((n+d+1:ℕ):ℝ)^j) := by
          simpa only [hidx] using coeff_derivativeDescent_normalized a n d j hjN
        change Tendsto
          (fun d : ℕ => (((-1:ℝ)^j * normalizedElementary a (n+d) j) *
            ((n+1).descFactorial j:ℝ)) /
              (((n+d+1).descFactorial j:ℝ)/((n+d+1:ℕ):ℝ)^j)) atTop
          (𝓝 (((-1:ℝ)^j * E j) * ((n+1).descFactorial j:ℝ) / 1)) at h
        simpa only [he, div_one] using h
    · rw [coeff_infinityRowPolynomial_above c (n+1) k (by omega)]
      have he (d : ℕ) : rowCoefficients (b d) k = 0 := by
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rowPolynomial_natDegree]; omega)
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  obtain ⟨r,hr⟩ := exists_row_of_coefficients_tendsto (n+1) b
    (infinityRowPolynomial c (n+1)).coeff hc
  exact ⟨r, Polynomial.ext (congrFun hr)⟩

/-- A common real elementary limit sequence produces a full derivative-consistent array. -/
theorem exists_derivative_consistent_of_elementary_limits (a : Draft.Array) (E : ℕ → ℝ)
    (hE : ∀ j, Tendsto (fun m => normalizedElementary a m j) atTop (𝓝 (E j))) :
    ∃ b : Draft.Array,
      (∀ n, b n = derivativeRow (n+1) (b (n+1))) ∧
      ∀ n, rowPolynomial (b n) = infinityRowPolynomial (fun j => (-1:ℝ)^j * E j) (n+1) := by
  choose b hb using exists_row_of_elementary_limits a E hE
  refine ⟨b, ?_, hb⟩
  intro n
  exact (derivativeRow_eq_of_sharedCoefficients (n+1) _ (b (n+1)) (b n) (hb (n+1)) (hb n)).symm

lemma derivativeCoefficients_of_shared (a : Draft.Array) (c : ℕ → ℝ)
    (hrows : ∀ n, rowPolynomial (a n) = infinityRowPolynomial c (n+1))
    (p : ℕ) (hp : 0 < p) : derivativeCoefficients a p = c p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [derivativeCoefficients, hrows]
  have h := coeff_infinityRowPolynomial_rev c (j+1) (j+1) (Nat.succ_pos j) le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [h]
  field_simp

/-- Real-rooted normalized derivative limits produce every canonical coefficient family. -/
theorem exists_derivative_consistent_canonical (ω : Omega) :
    ∃ b : Draft.Array, (∀ n, b n = derivativeRow (n+1) (b (n+1))) ∧
      ∀ n, rowPolynomial (b n) =
        infinityRowPolynomial (fun j => (-1:ℝ)^j * canonicalElementary ω j) (n+1) := by
  obtain ⟨a,ha⟩ := exists_ovLimit ω
  exact exists_derivative_consistent_of_elementary_limits a (canonicalElementary ω)
    (tendsto_normalizedElementary_of_ovLimit ha)

/-- Existence in Proposition 2.4, with the prescribed boundary parameter. -/
theorem exists_derivative_consistent_ovLimit (ω : Omega) :
    ∃ a : Draft.Array, (∀ n, a n = derivativeRow (n+1) (a (n+1))) ∧ OVLimit a ω := by
  obtain ⟨a,ha,hrows⟩ := exists_derivative_consistent_canonical ω
  exact ⟨a,ha,ovLimit_of_shared_canonicalElementary a ω hrows⟩

/-- The prescribed O-V parameter labels exactly one derivative-consistent array. -/
theorem existsUnique_derivative_consistent_ovLimit (ω : Omega) :
    ∃! a : Draft.Array, (∀ n, a n = derivativeRow (n+1) (a (n+1))) ∧ OVLimit a ω := by
  obtain ⟨a,ha,hω⟩ := exists_derivative_consistent_ovLimit ω
  refine ⟨a,⟨ha,hω⟩,?_⟩
  intro b hb
  exact derivative_consistent_array_eq_of_ovLimit b a hb.1 ha hb.2 hω

end OrbitalBeta.Foundations
