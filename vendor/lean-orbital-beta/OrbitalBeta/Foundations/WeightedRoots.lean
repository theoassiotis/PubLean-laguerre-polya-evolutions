module

public import OrbitalBeta.Foundations.DirichletWeights
public import LaguerreGeneral.Internal.ResiduePolynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic



@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft
open LaguerreGeneral.Internal

private theorem nodal_reverse {N : ℕ} (x : Fin N → ℝ) :
    Lagrange.nodal Finset.univ (fun i : Fin N => x i.rev) = Lagrange.nodal Finset.univ x := by
  unfold Lagrange.nodal
  exact Equiv.prod_comp Fin.revPerm (fun i => Polynomial.X - Polynomial.C (x i))

private theorem nodal_reverse_erase {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    Lagrange.nodal (Finset.univ.erase j) (fun i : Fin N => x i.rev) =
      Lagrange.nodal (Finset.univ.erase j.rev) x := by
  classical
  unfold Lagrange.nodal
  apply Finset.prod_equiv Fin.revPerm
  · intro i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Fin.revPerm_apply, ne_eq,
      Fin.rev_inj]
  · intro i _
    rfl

theorem residuePolynomial_reverse {n : ℕ} (b : Row (n+1)) (w : Fin (n+1) → ℝ) :
    residuePolynomial n (fun i => b.val i.rev) (fun i => w i.rev) = deletionPolynomial b w := by
  classical
  unfold residuePolynomial
  simp_rw [nodal_reverse_erase]
  unfold deletionPolynomial
  exact Equiv.sum_comp Fin.revPerm (fun j => Polynomial.C (w j) *
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b.val k)))

theorem weightedRoots_exists_strict {n : ℕ} (b : Row (n+1)) (hb : StrictAnti b.val)
    (w : Fin (n+1) → ℝ) (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) :
    ∃ a : Row n, Interlaces a b ∧ rowCoefficients a = deletionCoefficients b w := by
  let x : Fin (n+1) → ℝ := fun i => b.val i.rev
  have hx : StrictMono x := hb.comp Fin.rev_strictAnti
  have hwrev : ∀ j : Fin (n+1), 0 < w j.rev := fun j => hw j.rev
  have hsumrev : ∑ j : Fin (n+1), w j.rev = 1 := by
    simpa only [Fin.revPerm_apply] using (Equiv.sum_comp Fin.revPerm w).trans hsum
  obtain ⟨y, ⟨hy, hres⟩, _⟩ := residueWeightExpr_existsUnique n x hx
    (fun j => w j.rev) hwrev hsumrev
  have hym : StrictMono y := by
    intro i j hij
    exact ((hy i).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij))).trans (hy j).1
  let a : Row n := ⟨fun i => y i.rev, fun i j hij => hym.monotone (Fin.rev_le_rev.mpr hij)⟩
  have hp : rowPolynomial a = deletionPolynomial b w := by
    calc
      rowPolynomial a = Lagrange.nodal Finset.univ y := nodal_reverse y
      _ = residuePolynomial n x (fun j => w j.rev) := by
        simpa only [residuePolynomial, hres] using lower_nodal_eq_residue_sum n x hx y
      _ = deletionPolynomial b w := residuePolynomial_reverse b w
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hi := hy i.rev
    simpa only [x, a, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] using
      And.intro hi.1.le hi.2.le
  · funext k
    exact congrArg (fun p : Polynomial ℝ => p.coeff k) hp

theorem isClosed_interlaces (n : ℕ) :
    IsClosed {p : Row n × Row (n+1) | Interlaces p.1 p.2} := by
  have hA (i : Fin n) : Continuous (fun p : Row n × Row (n+1) => p.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hB (i : Fin (n+1)) : Continuous (fun p : Row n × Row (n+1) => p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  simp only [Interlaces, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun i => (isClosed_le (hB i.succ) (hA i)).inter
    (isClosed_le (hA i) (hB i.castSucc))

theorem isClosed_weightedRoots (n : ℕ) (w : Fin (n+1) → ℝ) :
    IsClosed {p : Row n × Row (n+1) |
      Interlaces p.1 p.2 ∧ rowCoefficients p.1 = deletionCoefficients p.2 w} := by
  apply (isClosed_interlaces n).inter
  exact isClosed_eq ((continuous_rowCoefficients n).comp continuous_fst)
    ((continuous_deletionCoefficients_joint (n+1)).comp
      (continuous_snd.prodMk continuous_const))

def strictApproxRow {N : ℕ} (b : Row N) (m : ℕ) : Row N :=
  ⟨fun i => b.val i - ((i : ℕ) : ℝ) / ((m : ℝ)+1), by
    intro i j hij
    have hb := b.property hij
    have hidx : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have hdiv := div_le_div_of_nonneg_right hidx (by positivity : 0 ≤ (m : ℝ)+1)
    linarith⟩

theorem strictAnti_strictApproxRow {N : ℕ} (b : Row N) (m : ℕ) :
    StrictAnti (strictApproxRow b m).val := by
  intro i j hij
  have hb := b.property hij.le
  have hidx : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  have hdiv := div_lt_div_of_pos_right hidx (by positivity : 0 < (m : ℝ)+1)
  change b.val j - _ < b.val i - _
  linarith

theorem tendsto_strictApproxRow {N : ℕ} (b : Row N) :
    Tendsto (strictApproxRow b) atTop (𝓝 b) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have h : Tendsto
      (fun m : ℕ => b.val i - ((i : ℕ) : ℝ) * (1 / ((m : ℝ)+1))) atTop
      (𝓝 (b.val i - ((i : ℕ) : ℝ) * 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((i : ℕ) : ℝ))
  simpa only [strictApproxRow, mul_zero, sub_zero, mul_one_div] using h

theorem weightedRoots_exists {n : ℕ} (b : Row (n+1)) (w : Fin (n+1) → ℝ)
    (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) :
    ∃ a : Row n, Interlaces a b ∧ rowCoefficients a = deletionCoefficients b w := by
  have hex : ∀ m : ℕ, ∃ a : Row n,
      Interlaces a (strictApproxRow b m) ∧
      rowCoefficients a = deletionCoefficients (strictApproxRow b m) w :=
    fun m => weightedRoots_exists_strict (strictApproxRow b m)
      (strictAnti_strictApproxRow b m) w hw hsum
  choose a ha using hex
  let lo : Fin n → ℝ := fun _ => b.val (Fin.last n) - n
  let hi : Fin n → ℝ := fun _ => b.val ⟨0, Nat.zero_lt_succ n⟩
  have hab : ∀ m, (a m).val ∈ Icc lo hi := by
    intro m
    constructor
    · intro i
      have hl := (ha m).1 i |>.1
      have hb := b.property (Fin.le_last i.succ)
      have hidx : ((i.succ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.succ.is_le
      have hdiv : ((i.succ : ℕ) : ℝ) / ((m : ℝ)+1) ≤ ((i.succ : ℕ) : ℝ) :=
        div_le_self (by positivity) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))])
      change b.val (Fin.last n) - n ≤ (a m).val i
      change b.val i.succ - _ ≤ (a m).val i at hl
      linarith
    · intro i
      have hu := (ha m).1 i |>.2
      have hb := b.property (Fin.zero_le i.castSucc)
      change b.val i.castSucc ≤ b.val ⟨0, Nat.zero_lt_succ n⟩ at hb
      have hdiv : 0 ≤ ((i.castSucc : ℕ) : ℝ) / ((m : ℝ)+1) := by positivity
      change (a m).val i ≤ b.val ⟨0, Nat.zero_lt_succ n⟩
      change (a m).val i ≤ b.val i.castSucc - _ at hu
      linarith
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_Icc : IsCompact (Icc lo hi)).tendsto_subseq hab
  have hav : Antitone v := isClosed_antitone.mem_of_tendsto hv
    (Eventually.of_forall fun m => (a (φ m)).property)
  let limitRow : Row n := ⟨v, hav⟩
  have halim : Tendsto (a ∘ φ) atTop (𝓝 limitRow) := tendsto_subtype_rng.mpr hv
  have hp : Interlaces limitRow b ∧ rowCoefficients limitRow = deletionCoefficients b w :=
    (isClosed_weightedRoots n w).mem_of_tendsto
      (halim.prodMk_nhds ((tendsto_strictApproxRow b).comp hφ.tendsto_atTop))
      (Eventually.of_forall fun m => ha (φ m))
  exact ⟨limitRow, hp⟩

end OrbitalBeta.Foundations
