import ISDE.Approximation.WeakDeterminant
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Finite product integration by parts for scalar densities with weak
derivatives. This is the product-test step in (60), also valid for
the finite pieces with derivative jumps at knots. -/

open MeasureTheory Set
open scoped BigOperators ContDiff LineDeriv SchwartzMap

namespace ISDE.Approximation

theorem integrable_tensor_mul {K : ℕ} {p : Fin K → ℝ → ℝ}
    (hp : ∀ i, Integrable (p i)) (h : 𝓢(Fin K → ℝ, ℝ)) :
    Integrable (fun x => (∏ i, p i (x i)) * h x) := by
  have hI := Integrable.fintype_prod (μ := fun _ : Fin K => (volume : Measure ℝ)) hp
  rw [← volume_pi] at hI
  exact hI.mul_bdd h.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (SchwartzMap.norm_le_seminorm (𝕜 := ℝ) h))

private theorem integral_tensor_slice {K : ℕ} (j : Fin (K+1)) (p : Fin (K+1) → ℝ → ℝ)
    (hp : ∀ i, Integrable (p i)) (h : 𝓢(Fin (K+1) → ℝ, ℝ)) :
    (∫ x, (∏ i, p i (x i)) * h x) =
      ∫ z : Fin K → ℝ, (∏ i : Fin K, p (j.succAbove i) (z i)) *
        ∫ a : ℝ, p j a * h (j.insertNth a z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => ℝ) j
  let F (x : Fin (K+1) → ℝ) := (∏ i, p i (x i)) * h x
  have hF : Integrable F := integrable_tensor_mul hp h
  have he : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin K → ℝ)))
      (volume : Measure (Fin (K+1) → ℝ)) := by
    simpa only [e, volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => (volume : Measure ℝ)) j).symm
  have hG := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  change (∫ x, F x) = _
  rw [← he.integral_comp' F]
  change (∫ x, (F ∘ e.symm) x ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod_symm _ hG]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  change F (e.symm (a,z)) = _
  simp only [F, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  rw [j.prod_univ_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

private theorem contDiff_insertNth_slice {K : ℕ} (j : Fin (K+1)) (z : Fin K → ℝ) :
    ContDiff ℝ ∞ (fun a : ℝ => j.insertNth (α := fun _ => ℝ) a z) := by
  apply contDiff_pi.mpr
  rw [j.forall_iff_succAbove]
  constructor
  · have h : ContDiff ℝ ∞ (fun a : ℝ => a) := contDiff_id
    simpa only [Fin.insertNth_apply_same] using h
  · intro i
    simpa only [Fin.insertNth_apply_succAbove] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => z i))

private theorem hasDerivAt_insertNth_slice {K : ℕ} (j : Fin (K+1)) (z : Fin K → ℝ) (a : ℝ) :
    HasDerivAt (fun b : ℝ => j.insertNth (α := fun _ => ℝ) b z)
      (Pi.single (M := fun _ => ℝ) j (1 : ℝ)) a := by
  apply hasDerivAt_pi.mpr
  rw [j.forall_iff_succAbove]
  constructor
  · simpa only [Fin.insertNth_apply_same, Pi.single_eq_same] using hasDerivAt_id' a
  · intro i
    simpa only [Fin.insertNth_apply_succAbove, Pi.single_apply, ite_eq_right (j.succAbove_ne i)]
      using hasDerivAt_const a (z i)

private theorem hasCompactSupport_insertNth_slice {K : ℕ}
    (j : Fin (K+1)) (z : Fin K → ℝ) {h : (Fin (K+1) → ℝ) → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (fun a : ℝ => h (j.insertNth a z)) := by
  have hk := hh.image (continuous_apply j)
  refine HasCompactSupport.intro' hk hk.isClosed fun a ha => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact ha ⟨j.insertNth a z, hmem, Fin.insertNth_apply_same (α := fun _ => ℝ) j a z⟩

private theorem deriv_insertNth_slice {K : ℕ}
    (j : Fin (K+1)) (z : Fin K → ℝ) (h : 𝓢(Fin (K+1) → ℝ, ℝ)) (a : ℝ) :
    deriv (fun b : ℝ => h (j.insertNth b z)) a =
      (∂_{Pi.single (M := fun _ => ℝ) j (1 : ℝ)} h : 𝓢(Fin (K+1) → ℝ, ℝ)) (j.insertNth a z) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact ((h.differentiable.differentiableAt.hasFDerivAt).comp_hasDerivAt a
    (hasDerivAt_insertNth_slice j z a)).deriv

/-- Transfer one coordinate derivative from the density to the test.
The other coordinate factors are unchanged. -/
theorem integral_tensor_by_parts {K : ℕ}
    (j : Fin K) (p q : Fin K → ℝ → ℝ)
    (hp : ∀ i, Integrable (p i)) (hq : ∀ i, Integrable (q i))
    (hrest : ∀ i, i ≠ j → p i = q i)
    (hpair : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ a, p j a * f a) = -(∫ a, q j a * deriv f a))
    (h : 𝓢(Fin K → ℝ, ℝ)) (hh : HasCompactSupport (h : (Fin K → ℝ) → ℝ)) :
    (∫ x, (∏ i, p i (x i)) * h x) =
      -(∫ x : Fin K → ℝ, (∏ i, q i (x i)) *
        (∂_{Pi.single (M := fun _ => ℝ) j (1 : ℝ)} h : 𝓢(Fin K → ℝ, ℝ)) x) := by
  cases K with
  | zero => exact Fin.elim0 j
  | succ K =>
    rw [integral_tensor_slice j p hp h, integral_tensor_slice j q hq, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    have hf : ContDiff ℝ ∞ (fun a : ℝ => h (j.insertNth a z)) :=
      h.smooth'.comp (contDiff_insertNth_slice j z)
    have hs := hasCompactSupport_insertNth_slice j z hh
    rw [hpair (fun a => h (j.insertNth a z)) hf hs]
    simp_rw [deriv_insertNth_slice j z h, hrest _ (j.succAbove_ne _), mul_neg]

/-- Transfer a list of coordinate derivatives from a product of scalar
functions to the test. The reversal is the order of adjoints. -/
theorem integral_tensor_by_parts_list {K : ℕ} (p : Fin K → ℕ → ℝ → ℝ) (d : Fin K → ℕ)
    (hI : ∀ i r, r ≤ d i → Integrable (p i r))
    (hpair : ∀ i r, r < d i → ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ a, p i (r+1) a * f a) = -(∫ a, p i r a * deriv f a))
    (L : List (Fin K)) (hL : ∀ i, L.count i ≤ d i)
    (h : 𝓢(Fin K → ℝ, ℝ)) (hh : HasCompactSupport (h : (Fin K → ℝ) → ℝ)) :
    (∫ x, (∏ i, p i (L.count i) (x i)) * h x) =
      (-1 : ℝ)^L.length *
        ∫ x, (∏ i, p i 0 (x i)) *
          applyDirections ((L.map (fun i => Pi.single (M := fun _ => ℝ) i (1 : ℝ))).reverse) h x := by
  induction L generalizing h with
  | nil => simp
  | cons j L ih =>
    have hbound (i : Fin K) : L.count i ≤ d i := by
      have hle := hL i
      by_cases hx : i = j
      · subst i
        simp [List.count_cons] at hle
        omega
      · simpa [List.count_cons, hx, Ne.symm hx] using hle
    have hj : L.count j < d j := by
      have he := hL j
      simp [List.count_cons] at he
      omega
    let v : Fin K → ℝ := Pi.single j (1 : ℝ)
    have hpair' : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        (∫ a, p j ((j::L).count j) a * f a) = -(∫ a, p j (L.count j) a * deriv f a) := by
      intro f hf hs
      simpa [List.count_cons, Nat.add_comm] using hpair j (L.count j) hj f hf hs
    have hstep := integral_tensor_by_parts j (fun i => p i ((j::L).count i)) (fun i => p i (L.count i))
      (fun i => hI i _ (hL i)) (fun i => hI i _ (hbound i))
      (fun i hi => by simp [List.count_cons, hi, Ne.symm hi]) hpair' h hh
    have hh' : HasCompactSupport ((∂_{v} h : 𝓢(Fin K → ℝ, ℝ)) : (Fin K → ℝ) → ℝ) :=
      hh.of_isClosed_subset isClosed_closure (SchwartzMap.tsupport_lineDerivOp_subset v h)
    rw [hstep, ih hbound (∂_{v} h) hh']
    simp only [List.length_cons, List.map_cons, List.reverse_cons, applyDirections_append,
      applyDirections_cons, applyDirections_nil, pow_succ]
    change -((-1 : ℝ)^L.length * _) = (-1 : ℝ)^L.length * (-1) * _
    ring

end ISDE.Approximation
