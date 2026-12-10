import GLNSpde.Entire.GLPositiveContourRoots
import GLNSpde.Entire.HuaPickrellZeroWindows

/-! Strict positive reciprocal roots admit fixed isolating circles on
finitely many closed windows of a compact time interval, as in the
proof of Proposition 2.20 in §2.4. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace GLNSpde
open Draft

/-- Read the positive reciprocal zero from an entire path in its
canonical enhanced coordinates. -/
def glReciprocalZeroOnPath (p : Path LPPlus) (i : ℕ) (t : Time) : ℝ :=
  glReciprocalZero (positiveCanonicalHomeomorph.symm (p t)) i

theorem continuous_glReciprocalZeroOnPath (p : Path LPPlus)
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i : ℕ) :
    Continuous (glReciprocalZeroOnPath p i) := by
  change Continuous (fun t => ((positiveCanonicalHomeomorph.symm (p t)).val.1 i)⁻¹)
  exact ((continuous_apply i).comp ((continuous_fst.comp continuous_subtype_val).comp
    (positiveCanonicalHomeomorph.symm.continuous.comp p.continuous))).inv₀ (fun t => (hp t).2 i |>.ne')

/-- The closed disk separates the chosen reciprocal zero from all other
labels, with the chosen zero in the open disk. -/
def glPositiveDiskIsolatesZero (p : Path LPPlus) (i : ℕ) (t : Time) (c : ℂ) (r : ℝ) : Prop :=
  (glReciprocalZeroOnPath p i t : ℂ) ∈ ball c r ∧
    ∀ j ≠ i, (glReciprocalZeroOnPath p j t : ℂ) ∉ closedBall c r

/-- An isolating disk on a strict path contains a single simple zero and
has no zero on its boundary. -/
theorem glPositiveDiskIsolatesZero_simpleRoot {p : Path LPPlus} {i : ℕ} {t : Time} {c : ℂ} {r : ℝ}
    (hp : strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1)
    (hD : glPositiveDiskIsolatesZero p i t c r) :
    let u : ℂ := (glReciprocalZeroOnPath p i t : ℝ)
    u ∈ ball c r ∧ (p t).val.val u = 0 ∧ deriv (p t).val.val u ≠ 0 ∧
      ∀ z ∈ closedBall c r, z ≠ u → (p t).val.val z ≠ 0 := by
  let v := positiveCanonicalHomeomorph.symm (p t)
  let u : ℂ := (glReciprocalZero v i : ℝ)
  have hF : positiveCanonicalHomeomorph v = p t := positiveCanonicalHomeomorph.apply_symm_apply _
  have hZero : ∀ z : ℂ, (p t).val.val z = 0 ↔ ∃ j, z = (glReciprocalZeroOnPath p j t : ℂ) := by
    rw [← hF]
    exact fun z => glPositiveEntire_eq_zero_iff v hp z
  refine ⟨hD.1, (hZero u).2 ⟨i,rfl⟩, ?_, ?_⟩
  · rw [← hF]
    exact glPositiveEntire_deriv_at_reciprocal_ne_zero v hp i
  · intro z hz hne hz₀
    obtain ⟨j,rfl⟩ := (hZero z).mp hz₀
    exact hD.2 j (fun hj => hne (by rw [hj])) hz

theorem glPositiveDiskIsolatesZero_sphere_ne_zero {p : Path LPPlus} {i : ℕ} {t : Time} {c : ℂ} {r : ℝ}
    (hp : strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1)
    (hD : glPositiveDiskIsolatesZero p i t c r) :
    ∀ z ∈ sphere c r, (p t).val.val z ≠ 0 := by
  intro z hz
  apply (glPositiveDiskIsolatesZero_simpleRoot hp hD).2.2.2 z (sphere_subset_closedBall hz)
  rintro rfl
  exact (mem_ball.mp hD.1).ne (mem_sphere.mp hz)

/-- In a neighborhood of any time, a fixed disk isolates the marked
root. Only its adjacent ordered roots enter its construction. -/
theorem eventually_glPositiveDiskIsolatesZero (p : Path LPPlus)
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i : ℕ) (s : Time) :
    ∃ r > 0, r < glReciprocalZeroOnPath p i s ∧
      ∀ᶠ t in 𝓝 s, glPositiveDiskIsolatesZero p i t (glReciprocalZeroOnPath p i s : ℂ) r := by
  let q (t : Time) (j : ℕ) := glReciprocalZeroOnPath p j t
  obtain ⟨r,hr,hR,hLocal⟩ := eventually_isolatingInterval_of_positive_strictMono
    (q := q) (continuous_glReciprocalZeroOnPath p hp)
    (fun t => strictMono_glReciprocalZero _ (hp t)) (fun t j => glReciprocalZero_pos _ (hp t) j) s i
  refine ⟨r,hr,hR,?_⟩
  filter_upwards [hLocal] with t ht
  refine ⟨?_,?_⟩
  · simpa only [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq] using ht.1
  · intro j hj hh
    exact (ht.2 j hj).not_ge (by simpa only [mem_closedBall, Complex.isometry_ofReal.dist_eq, Real.dist_eq] using hh)

/-- The isolating contour can be chosen from the countable family with
rational real center and rational positive radius, and avoids zero. -/
theorem eventually_glPositiveRationalDiskIsolatesZero (p : Path LPPlus)
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i : ℕ) (s : Time) :
    ∃ c r : ℚ, 0 < r ∧ (0 : ℂ) ∉ closedBall ((c : ℝ) : ℂ) (r : ℝ) ∧
      ∀ᶠ t in 𝓝 s, glPositiveDiskIsolatesZero p i t ((c : ℝ) : ℂ) (r : ℝ) := by
  obtain ⟨R,hR,_,hDisk⟩ := eventually_glPositiveDiskIsolatesZero p hp i s
  have hPos : 0 < glReciprocalZeroOnPath p i s := glReciprocalZero_pos _ (hp s) _
  obtain ⟨c,r,hr,h0,hSub,hNear⟩ := eventually_mem_rationalDisk_of_continuousAt_ne_zero
    (glReciprocalZeroOnPath p i) s (continuous_glReciprocalZeroOnPath p hp i).continuousAt hPos.ne' hR
  refine ⟨c,r,hr,h0,?_⟩
  filter_upwards [hDisk,hNear] with t ht hInside
  exact ⟨hInside, fun j hj hIn => ht.2 j hj (hSub hIn)⟩

/-- Every compact prefix is covered by finitely many closed windows
with one rational isolating contour for the mark on each whole window. -/
theorem exists_glPositiveZeroWindows (p : Path LPPlus)
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1)
    (i : ℕ) (T : Time) :
    ∃ N : ℕ, 0 < N ∧ (⋃ j : Fin N, huaPickrellZeroWindow T N j) = Icc 0 T ∧
      ∃ c r : Fin N → ℚ, ∀ j : Fin N,
        0 < r j ∧ (0 : ℂ) ∉ closedBall ((c j : ℝ) : ℂ) (r j : ℝ) ∧
        ∀ t ∈ huaPickrellZeroWindow T N j, glPositiveDiskIsolatesZero p i t ((c j : ℝ) : ℂ) (r j : ℝ) :=
  exists_rationalDiskWindows (fun t c r => glPositiveDiskIsolatesZero p i t c r)
    (eventually_glPositiveRationalDiskIsolatesZero p hp i) T

end GLNSpde
