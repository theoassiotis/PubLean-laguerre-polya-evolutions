module

public import LaguerrePolyaEvolutions.BoundedItoData
public import LaguerrePolyaEvolutions.MartingaleMeshExpectations
public import LaguerreEvolution.Internal.BilinearDriftPerturbation

/-! Event expectations of the first and second Taylor mesh terms in the
finite-dimensional martingale problem. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft LaguerreGeneral.Internal

def meshIncrement {Ω : Type} (X : Process Ω ℝ) (T : Time) (n j : ℕ) (ω : Ω) : ℝ :=
  X (uniformItoTime T n (j + 1)) ω - X (uniformItoTime T n j) ω

def linearMesh {Ω : Type} (W X : Process Ω ℝ) (T : Time) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), W (uniformItoTime T n j) ω * meshIncrement X T n j ω

def bilinearMesh {Ω : Type} (W X Y : Process Ω ℝ) (T : Time) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), W (uniformItoTime T n j) ω *
    (meshIncrement X T n j ω * meshIncrement Y T n j ω)

def squaredMesh {Ω : Type} (X : Process Ω ℝ) (T : Time) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), meshIncrement X T n j ω ^ 2

theorem measurable_meshIncrement {Ω : Type} [MeasurableSpace Ω] {X : Process Ω ℝ}
    (hX : ∀ t, Measurable (X t)) (T : Time) (n j : ℕ) : Measurable (meshIncrement X T n j) :=
  (hX _).sub (hX _)

theorem measurable_linearMesh {Ω : Type} [MeasurableSpace Ω] {W X : Process Ω ℝ}
    (hW : ∀ t, Measurable (W t)) (hX : ∀ t, Measurable (X t)) (T : Time) (n : ℕ) :
    Measurable (linearMesh W X T n) :=
  Finset.measurable_fun_sum _ fun j _ => (hW _).mul (measurable_meshIncrement hX T n j)

theorem measurable_bilinearMesh {Ω : Type} [MeasurableSpace Ω] {W X Y : Process Ω ℝ}
    (hW : ∀ t, Measurable (W t)) (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (T : Time) (n : ℕ) : Measurable (bilinearMesh W X Y T n) :=
  Finset.measurable_fun_sum _ fun j _ => (hW _).mul
    ((measurable_meshIncrement hX T n j).mul (measurable_meshIncrement hY T n j))

private theorem norm_meshIncrement_le {Ω : Type} {X : Process Ω ℝ} {C : ℝ}
    (hX : ∀ t ω, ‖X t ω‖ ≤ C) (T : Time) (n j : ℕ) (ω : Ω) :
    ‖meshIncrement X T n j ω‖ ≤ 2 * C :=
  (norm_sub_le _ _).trans (by linarith [hX (uniformItoTime T n (j + 1)) ω, hX (uniformItoTime T n j) ω])

theorem integrable_linearMesh {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {W X : Process Ω ℝ} (hW : ∀ t, Measurable (W t)) (hX : ∀ t, Measurable (X t))
    {H C : ℝ} (hHb : ∀ t ω, ‖W t ω‖ ≤ H) (hCb : ∀ t ω, ‖X t ω‖ ≤ C) (T : Time) (n : ℕ) :
    Integrable (linearMesh W X T n) P := by
  apply integrable_finsetSum
  intro j _
  apply Integrable.of_bound ((hW _).mul (measurable_meshIncrement hX T n j)).aestronglyMeasurable
    (max H 0 * (2 * C))
  exact ae_of_all _ fun ω => by
    change ‖W (uniformItoTime T n j) ω * meshIncrement X T n j ω‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hHb _ _).trans (le_max_left _ _)) (norm_meshIncrement_le hCb T n j ω)
      (norm_nonneg _) (le_max_right _ _)

/-- The linear mesh sees only the drift primitive in initial-event means. -/
theorem setIntegral_linearMesh_eq_drift {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m}
    {W X M D : Process Ω ℝ} (hW : StronglyAdapted F W) (hM : Martingale M F P)
    (hDa : StronglyAdapted F D) (hX : ∀ t ω, X t ω = X 0 ω + M t ω + D t ω)
    {H C L : ℝ} (hHb : ∀ t ω, ‖W t ω‖ ≤ H) (hCb : ∀ t ω, ‖M t ω‖ ≤ C)
    (hLb : ∀ t ω, ‖D t ω‖ ≤ L) (T : Time) (n : ℕ) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫ ω in A, linearMesh W X T n ω ∂P) = ∫ ω in A, linearMesh W D T n ω ∂P := by
  have hdecomp (ω : Ω) : linearMesh W X T n ω = linearMesh W M T n ω + linearMesh W D T n ω := by
    unfold linearMesh
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have he : meshIncrement X T n j ω = meshIncrement M T n j ω + meshIncrement D T n j ω := by
      simp only [meshIncrement]
      rw [hX (uniformItoTime T n (j + 1)) ω, hX (uniformItoTime T n j) ω]
      ring
    rw [he, mul_add]
  have hm (t : Time) : Measurable (M t) := ((hM.stronglyAdapted t).mono (F.le t)).measurable
  have hw (t : Time) : Measurable (W t) := ((hW t).mono (F.le t)).measurable
  have hd (t : Time) : Measurable (D t) := ((hDa t).mono (F.le t)).measurable
  have hAgrid : MeasurableSet[F (uniformItoTime T n 0)] A := by
    rw [uniformItoTime_zero]
    exact hA
  have hzero : (∫ ω in A, linearMesh W M T n ω ∂P) = 0 := by
    apply setIntegral_weighted_martingale_mesh_eq_zero hM _ (uniformItoTime_mono T n) _ _
      (fun j => hW _) _ hAgrid
    intro j _
    apply Integrable.of_bound ((hw _).mul (measurable_meshIncrement hm T n j)).aestronglyMeasurable
      (max H 0 * (2 * C))
    exact ae_of_all _ fun ω => by
      change ‖W (uniformItoTime T n j) ω * meshIncrement M T n j ω‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul ((hHb _ _).trans (le_max_left _ _)) (norm_meshIncrement_le hCb T n j ω)
        (norm_nonneg _) (le_max_right _ _)
  simp_rw [hdecomp]
  rw [integral_add (integrable_linearMesh hw hm hHb hCb T n).integrableOn
      (integrable_linearMesh hw hd hHb hLb T n).integrableOn, hzero, zero_add]

/-- The bilinear martingale mesh sees only the compensator primitive in
initial-event means, with the full product bracket of the two coordinates. -/
theorem setIntegral_bilinearMesh_eq_compensator {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration Time m}
    {W M N B : Process Ω ℝ} (hW : StronglyAdapted F W)
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hMN : Martingale (fun t => M t * N t - B t) F P) (hBa : StronglyAdapted F B)
    {H C D L : ℝ} (hHb : ∀ t ω, ‖W t ω‖ ≤ H) (hCb : ∀ t ω, ‖M t ω‖ ≤ C)
    (hDb : ∀ t ω, ‖N t ω‖ ≤ D) (hLb : ∀ t ω, ‖B t ω‖ ≤ L)
    (T : Time) (n : ℕ) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫ ω in A, bilinearMesh W M N T n ω ∂P) = ∫ ω in A, linearMesh W B T n ω ∂P := by
  have hm (t : Time) : Measurable (M t) := ((hM.stronglyAdapted t).mono (F.le t)).measurable
  have hn (t : Time) : Measurable (N t) := ((hN.stronglyAdapted t).mono (F.le t)).measurable
  have hw (t : Time) : Measurable (W t) := ((hW t).mono (F.le t)).measurable
  have hb (t : Time) : Measurable (B t) := ((hBa t).mono (F.le t)).measurable
  have hprod (s t : Time) : Integrable (M s * N t) P := by
    apply Integrable.of_bound ((hm s).mul (hn t)).aestronglyMeasurable (max C 0 * D)
    exact ae_of_all _ fun ω => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul ((hCb s ω).trans (le_max_left _ _)) (hDb t ω)
        (norm_nonneg _) (le_max_right _ _)
  have hME (j : ℕ) := measurable_meshIncrement hm T n j
  have hNE (j : ℕ) := measurable_meshIncrement hn T n j
  have hBE (j : ℕ) := measurable_meshIncrement hb T n j
  have hPbd (j : ℕ) (ω : Ω) : ‖meshIncrement M T n j ω * meshIncrement N T n j ω‖ ≤
      max (2 * C) 0 * (2 * D) := by
    rw [norm_mul]
    exact mul_le_mul ((norm_meshIncrement_le hCb T n j ω).trans (le_max_left _ _))
      (norm_meshIncrement_le hDb T n j ω) (norm_nonneg _) (le_max_right _ _)
  have hInt (j : ℕ) : Integrable (meshIncrement M T n j * meshIncrement N T n j) P :=
    Integrable.of_bound ((hME j).mul (hNE j)).aestronglyMeasurable _ (ae_of_all _ (hPbd j))
  have hmInt : Integrable (bilinearMesh W M N T n) P := by
    apply integrable_finsetSum
    intro j _
    exact (hInt j).bdd_mul (hw _).aestronglyMeasurable (ae_of_all _ (hHb _))
  have hbInt := integrable_linearMesh (P := P) hw hb hHb hLb T n
  have hAgrid : MeasurableSet[F (uniformItoTime T n 0)] A := by
    rw [uniformItoTime_zero]
    exact hA
  have hzero : (∫ ω in A, bilinearMesh W M N T n ω - linearMesh W B T n ω ∂P) = 0 := by
    simp only [bilinearMesh, linearMesh, ← Finset.sum_sub_distrib, ← mul_sub]
    apply setIntegral_weighted_compensated_cross_mesh_eq_zero hM hN hMN _
      (uniformItoTime_mono T n) _ _ (fun j => hW _) hprod hInt _
      hAgrid
    intro j _
    have hi : Integrable (meshIncrement B T n j) P :=
      Integrable.of_bound (hBE j).aestronglyMeasurable _ (ae_of_all _ (norm_meshIncrement_le hLb T n j))
    exact ((hInt j).sub hi).bdd_mul (hw _).aestronglyMeasurable (ae_of_all _ (hHb _))
  rw [integral_sub hmInt.integrableOn hbInt.integrableOn] at hzero
  exact sub_eq_zero.mp hzero

private theorem bilinearMesh_sq_le {Ω : Type} {W X Y : Process Ω ℝ}
    {H : ℝ} (hH : 0 ≤ H) (hW : ∀ t ω, ‖W t ω‖ ≤ H) (T : Time) (n : ℕ) (ω : Ω) :
    bilinearMesh W X Y T n ω ^ 2 ≤
      (H ^ 2 / 2) * (squaredMesh X T n ω ^ 2 + squaredMesh Y T n ω ^ 2) := by
  have habs (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hnorm : |bilinearMesh W X Y T n ω| ≤ (H / 2) * (squaredMesh X T n ω + squaredMesh Y T n ω) := by
    unfold bilinearMesh squaredMesh
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [abs_mul]
    have hw := hW (uniformItoTime T n j) ω
    rw [Real.norm_eq_abs] at hw
    calc
      _ ≤ H * ((meshIncrement X T n j ω ^ 2 + meshIncrement Y T n j ω ^ 2) / 2) :=
        mul_le_mul hw (habs _ _) (abs_nonneg _) hH
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
  rw [sq_abs] at hs
  exact hs.trans (by
    nlinarith only [mul_nonneg (sq_nonneg H)
      (sq_nonneg (squaredMesh X T n ω - squaredMesh Y T n ω))])

private theorem squaredMesh_martingale_bound {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m} {M : Process Ω ℝ}
    (hM : Martingale M F P) {C : ℝ} (hC : 0 ≤ C) (hMb : ∀ t ω, ‖M t ω‖ ≤ C)
    (T : Time) (n : ℕ) : Integrable (fun ω => squaredMesh M T n ω ^ 2) P ∧
      (∫ ω, squaredMesh M T n ω ^ 2 ∂P) ≤ 128 * C ^ 4 := by
  simpa only [squaredMesh, meshIncrement, zero_mul, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, add_zero] using
    integral_quadratic_mesh_sq_le_of_lipschitz_drift (M := M) (A := fun _ ω => -M 0 ω)
      hM hM.stronglyAdapted (fun _ _ => by ring) hC
      (fun t => ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hMb t ω)
      (L := 0) (ae_of_all _ fun _ _ _ => by simp) T n

/-- Finite-variation drift contributes zero to the limit of each tested
bilinear Taylor mesh. Only the two diagonal mesh limits are needed for the
perturbation step. -/
theorem tendsto_setIntegral_bilinearMesh_sub_martingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {W X Y M N D E : Process Ω ℝ} (hW : StronglyAdapted F W)
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hXa : StronglyAdapted F X) (hYa : StronglyAdapted F Y)
    (hX : ∀ t ω, X t ω = X 0 ω + M t ω + D t ω)
    (hY : ∀ t ω, Y t ω = Y 0 ω + N t ω + E t ω)
    {H C Dn L K : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hNn : 0 ≤ Dn)
    (hWb : ∀ t ω, ‖W t ω‖ ≤ H) (hMb : ∀ t ω, ‖M t ω‖ ≤ C)
    (hNb : ∀ t ω, ‖N t ω‖ ≤ Dn)
    (hDlip : ∀ᵐ ω ∂P, ∀ s t : Time, |D t ω - D s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (hElip : ∀ᵐ ω ∂P, ∀ s t : Time, |E t ω - E s ω| ≤ K * |(t : ℝ) - (s : ℝ)|)
    (T : Time) {qm qn : Ω → ℝ}
    (hqm : TendstoInMeasure P (squaredMesh M T) atTop qm)
    (hqn : TendstoInMeasure P (squaredMesh N T) atTop qn) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, bilinearMesh W X Y T n ω - bilinearMesh W M N T n ω ∂P)
      atTop (𝓝 0) := by
  let R (n : ℕ) (ω : Ω) := bilinearMesh W X Y T n ω - bilinearMesh W M N T n ω
  have hmeas (Z : Process Ω ℝ) (hZ : StronglyAdapted F Z) (t : Time) : Measurable (Z t) :=
    ((hZ t).mono (F.le t)).measurable
  have hm (n : ℕ) : Measurable (R n) :=
    (measurable_bilinearMesh (hmeas W hW) (hmeas X hXa) (hmeas Y hYa) T n).sub
      (measurable_bilinearMesh (hmeas W hW) (hmeas M hM.stronglyAdapted)
        (hmeas N hN.stronglyAdapted) T n)
  have hmesh (Z M' D' : Process Ω ℝ) (h : ∀ t ω, Z t ω = Z 0 ω + M' t ω + D' t ω)
      (n j : ℕ) (ω : Ω) : meshIncrement Z T n j ω = meshIncrement D' T n j ω + meshIncrement M' T n j ω := by
    simp only [meshIncrement]
    rw [h (uniformItoTime T n (j + 1)) ω, h (uniformItoTime T n j) ω]
    ring
  have hlim : TendstoInMeasure P R atTop (fun _ => 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
    intro ns hns
    obtain ⟨φ, hφ, hφae⟩ := (hqm.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hψae⟩ := (hqn.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
    have hr := (hns.comp (hφ.comp hψ)).tendsto_atTop
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    filter_upwards [hDlip, hElip, hφae, hψae] with ω hd he hma hna
    let k (n : ℕ) := ns (φ (ψ n))
    have hda := (lipschitz_quadratic_mesh_tendsto_zero D T ω hd).comp hr
    have hea := (lipschitz_quadratic_mesh_tendsto_zero E T ω he).comp hr
    have hma' := hma.comp hψ.tendsto_atTop
    let Cw : ℝ≥0 := ⟨H, hH⟩
    have hh := weighted_bilinear_perturbation_tendsto
      (fun n j => meshIncrement D T (k n) j ω) (fun n j => meshIncrement E T (k n) j ω)
      (fun n j => meshIncrement M T (k n) j ω) (fun n j => meshIncrement N T (k n) j ω)
      (fun n j => W (uniformItoTime T (k n) j) ω) (fun n => k n + 1) Cw
      (fun n j _ => by
        change |W (uniformItoTime T (k n) j) ω| ≤ H
        simpa only [Real.norm_eq_abs] using hWb (uniformItoTime T (k n) j) ω)
      hda hea (qm ω) (qn ω) hma' hna
    change Tendsto (fun n => R (k n) ω) atTop _
    unfold R bilinearMesh
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub, hmesh X M D hX, hmesh Y N E hY]
    exact hh
  let cx := 128 * C ^ 4 + 8 * (L * (T : ℝ)) ^ 4
  let cy := 128 * Dn ^ 4 + 8 * (K * (T : ℝ)) ^ 4
  have hqX (n : ℕ) : Integrable (fun ω => squaredMesh X T n ω ^ 2) P ∧
      (∫ ω, squaredMesh X T n ω ^ 2 ∂P) ≤ cx :=
    integral_quadratic_mesh_sq_le_of_lipschitz_drift hM hXa hX hC
      (fun t => ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hMb t ω) hDlip T n
  have hqY (n : ℕ) : Integrable (fun ω => squaredMesh Y T n ω ^ 2) P ∧
      (∫ ω, squaredMesh Y T n ω ^ 2 ∂P) ≤ cy :=
    integral_quadratic_mesh_sq_le_of_lipschitz_drift hN hYa hY hNn
      (fun t => ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hNb t ω) hElip T n
  have hbd (n : ℕ) (ω : Ω) : R n ω ^ 2 ≤ H ^ 2 * (squaredMesh X T n ω ^ 2 + squaredMesh Y T n ω ^ 2 +
      squaredMesh M T n ω ^ 2 + squaredMesh N T n ω ^ 2) := by
    dsimp only [R]
    nlinarith only [bilinearMesh_sq_le hH hWb (X := X) (Y := Y) T n ω,
      bilinearMesh_sq_le hH hWb (X := M) (Y := N) T n ω,
      sq_nonneg (bilinearMesh W X Y T n ω + bilinearMesh W M N T n ω)]
  have hDom (n : ℕ) : Integrable (fun ω => H ^ 2 * (squaredMesh X T n ω ^ 2 + squaredMesh Y T n ω ^ 2 +
      squaredMesh M T n ω ^ 2 + squaredMesh N T n ω ^ 2)) P :=
    ((((hqX n).1.add (hqY n).1).add (squaredMesh_martingale_bound hM hC hMb T n).1).add
      (squaredMesh_martingale_bound hN hNn hNb T n).1).const_mul _
  have hi (n : ℕ) : Integrable (fun ω => R n ω ^ 2) P :=
    (hDom n).mono' ((hm n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbd n ω)
  change Tendsto (fun n => ∫ ω in A, R n ω ∂P) atTop _
  apply tendsto_setIntegral_zero_of_inMeasure_of_secondMomentBound
    (fun n => (hm n).aestronglyMeasurable) hi (C := H ^ 2 * (cx + cy + 128 * C ^ 4 + 128 * Dn ^ 4))
      (by dsimp [cx, cy]; positivity) _ hlim A
  intro n
  refine (integral_mono (hi n) (hDom n) (hbd n)).trans ?_
  have hm' := squaredMesh_martingale_bound hM hC hMb T n
  have hn' := squaredMesh_martingale_bound hN hNn hNb T n
  have hXY : Integrable (fun ω => squaredMesh X T n ω ^ 2 + squaredMesh Y T n ω ^ 2) P :=
    (hqX n).1.add (hqY n).1
  have hXYM : Integrable (fun ω => squaredMesh X T n ω ^ 2 + squaredMesh Y T n ω ^ 2 +
      squaredMesh M T n ω ^ 2) P := hXY.add hm'.1
  rw [integral_const_mul, integral_add hXYM hn'.1,
    integral_add hXY hm'.1, integral_add (hqX n).1 (hqY n).1]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (hqX n).2 (hqY n).2) hm'.2) hn'.2)
    (sq_nonneg _)

theorem integrable_bilinearMesh {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {W X Y : Process Ω ℝ} (hW : ∀ t, Measurable (W t)) (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) {H C D : ℝ} (hHb : ∀ t ω, ‖W t ω‖ ≤ H)
    (hCb : ∀ t ω, ‖X t ω‖ ≤ C) (hDb : ∀ t ω, ‖Y t ω‖ ≤ D) (T : Time) (n : ℕ) :
    Integrable (bilinearMesh W X Y T n) P := by
  apply integrable_finsetSum
  intro j _
  apply Integrable.of_bound ((hW _).mul ((measurable_meshIncrement hX T n j).mul
      (measurable_meshIncrement hY T n j))).aestronglyMeasurable
    (max H 0 * (max (2*C) 0 * (2*D)))
  exact ae_of_all _ fun ω => by
    change ‖W (uniformItoTime T n j) ω * (meshIncrement X T n j ω * meshIncrement Y T n j ω)‖ ≤ _
    rw [norm_mul, norm_mul]
    apply mul_le_mul ((hHb _ _).trans (le_max_left _ _)) _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_max_right _ _)
    exact mul_le_mul ((norm_meshIncrement_le hCb T n j ω).trans (le_max_left _ _))
      (norm_meshIncrement_le hDb T n j ω) (norm_nonneg _) (le_max_right _ _)

end LaguerrePolyaEvolutions
