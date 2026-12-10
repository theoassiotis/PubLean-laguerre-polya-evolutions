import GLNSpde.Entire.HuaPickrellFiniteDriftLimit

/-! Uniform compact-prefix convergence of the finite marked Hua–Pickrell
drift in the simple-root chart of the logarithmic derivative. -/

noncomputable section

open Filter Set
open scoped Topology

namespace GLNSpde

open Draft

/-- The marked finite rank is counted down from the positive edge and
up from the negative edge. Padded initial levels use rank zero. -/
def hpFiniteMarkedRowIndex (n : ℕ) (j : ZeroIndex) : Fin (n+1) :=
  let depth := j.elim id id
  let i : Fin (n+1) := if h : depth < n+1 then ⟨depth,h⟩ else 0
  match j with
  | .inl _ => i.rev
  | .inr _ => i

/-- When the clipped canonical coordinate is nonzero, it is exactly the
corresponding positive or negative rank in the scaled row. -/
theorem signedParticle_finitePolynomial_eq_marked_of_nonzero (n : ℕ) (x : W (n+1))
    (j : ZeroIndex) (hj : j.elim id id < n+1)
    (hNZ : signedParticle (signedCanonicalHomeomorph.symm (finiteSignedPolynomial (n+1) x)) j ≠ 0) :
    signedParticle (signedCanonicalHomeomorph.symm (finiteSignedPolynomial (n+1) x)) j =
      scaledRow x.val (hpFiniteMarkedRowIndex n j) := by
  rw [finiteSignedPolynomial_eq_canonical, Homeomorph.symm_apply_apply] at hNZ ⊢
  cases j with
  | inr j =>
    change j < n+1 at hj
    let i : Fin (n+1) := ⟨j,hj⟩
    let y := scaledRow x.val i
    have he : signedParticle (finiteSignedState x) (.inr j) = max y 0 := by
      change (finiteSignedState x).val.1 j = _
      simp [finiteSignedState_data, signedEmbedding, zeroPad, hj, y, i]
    have hY : 0 ≤ y := by
      by_contra! h
      exact hNZ (he.trans (max_eq_right h.le))
    rw [he, max_eq_left hY]
    simp [hpFiniteMarkedRowIndex, hj, y, i]
  | inl j =>
    change j < n+1 at hj
    let i : Fin (n+1) := ⟨j,hj⟩
    let y := scaledRow x.val i.rev
    have he : signedParticle (finiteSignedState x) (.inl j) = -max (-y) 0 := by
      change -(finiteSignedState x).val.2.1 j = _
      simp [finiteSignedState_data, signedEmbedding, zeroPad, hj, y, i]
    have hY : y ≤ 0 := by
      by_contra! h
      apply hNZ
      rw [he, max_eq_right (neg_nonpos.mpr h.le), neg_zero]
    rw [he, max_eq_left (neg_nonneg.mpr hY), neg_neg]
    simp [hpFiniteMarkedRowIndex, hj, y, i]

private theorem continuous_signedParticle_at_label (j : ZeroIndex) :
    Continuous (fun v : Upsilon => signedParticle v j) :=
  (continuous_apply j).comp continuous_signedParticle

private theorem label_ne_zero_of_labelsSignedZeros {f : Entire} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f roots) (i : ZeroIndex) : roots i ≠ 0 := by
  cases i with
  | inl i => exact (h.2.1 i).ne
  | inr i => exact (h.2.2.2.1 i).ne'

private theorem eventually_hpFiniteMarkedRowIndex_in_rank (j : ZeroIndex) : ∀ᶠ n in atTop, j.elim id id < n+1 := by
  filter_upwards [eventually_ge_atTop (j.elim id id)] with n hn
  exact Nat.lt_succ_of_le hn

/-- Along a compact time interval on which the limiting marked coordinate
never vanishes, every sufficiently large finite polynomial uses its actual
scaled row coordinate at that mark. -/
theorem eventually_eqOn_hpFinite_markedCoordinate (x : ∀ n, Path (W (n+1)))
    (p : Path (LP (1/2))) (j : ZeroIndex) (T : Time)
    (hP : Tendsto (fun n => (finiteSignedPolynomial (n+1)).comp (x n)) atTop (𝓝 p))
    (hNZ : ∀ t ≤ T, signedParticle (signedCanonicalHomeomorph.symm (p t)) j ≠ 0) :
    ∀ᶠ n in atTop, EqOn
      (fun t => signedParticle (signedCanonicalHomeomorph.symm (finiteSignedPolynomial (n+1) (x n t))) j)
      (fun t => scaledRow (x n t).val (hpFiniteMarkedRowIndex n j)) (Icc 0 T) := by
  let Y (f : LP (1/2)) := signedParticle (signedCanonicalHomeomorph.symm f) j
  have hY : Continuous Y := (continuous_signedParticle_at_label j).comp signedCanonicalHomeomorph.symm.continuous
  have hOpen : IsOpen {f | Y f ≠ 0} := isOpen_ne_fun hY continuous_const
  have hMap : MapsTo p (Icc 0 T) {f | Y f ≠ 0} := fun t ht => hNZ t ht.2
  have hAll := hP.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hOpen).mem_nhds hMap)
  filter_upwards [hAll, eventually_hpFiniteMarkedRowIndex_in_rank j] with n hn hRank t ht
  exact signedParticle_finitePolynomial_eq_marked_of_nonzero n (x n t) j hRank (hn ht)

private def hpMarkJetPt (q : ℝ × (Entire × ℝ)) : Entire × ℂ := (q.2.1, (q.2.2 : ℂ)⁻¹)

/-- Nonzero signed marks at which the limiting entire function has a
nonzero derivative in the reciprocal coordinate. -/
def hpMarkedJetChart : Set (ℝ × (Entire × ℝ)) :=
  {q | q.2.2 ≠ 0} ∩ hpMarkJetPt ⁻¹' {q | deriv q.1.val q.2 ≠ 0}

private theorem continuousOn_hpMarkJetPt :
    ContinuousOn hpMarkJetPt {q : ℝ × (Entire × ℝ) | q.2.2 ≠ 0} := by
  have he : Continuous (fun q : ℝ × (Entire × ℝ) => q.2.1) := continuous_fst.comp continuous_snd
  have hy : Continuous (fun q : ℝ × (Entire × ℝ) => (q.2.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
  exact he.continuousOn.prodMk (hy.continuousOn.inv₀ fun _ hy₀ => Complex.ofReal_ne_zero.mpr hy₀)

theorem isOpen_hpMarkedJetChart : IsOpen hpMarkedJetChart := by
  have hD : Continuous (fun q : Entire × ℂ => deriv q.1.val q.2) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)
  exact continuousOn_hpMarkJetPt.isOpen_inter_preimage
    (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const) (isOpen_ne_fun hD continuous_const)

/-- The finite scaled drift expressed using the reciprocal spectral jet.
The first component is the inverse finite rank, or zero at the limit. -/
def hpScaledDriftJet (s : ℂ) (q : ℝ × (Entire × ℝ)) : ℝ :=
  let ε := q.1
  let y := q.2.2
  let u := (y : ℂ)⁻¹
  let ρ := (logDeriv (dslope q.2.1.val u) u).re
  show ℝ from -2 * s.re * y - 2 * (1 + y⁻¹^2 * ε^2) * ρ + 2 * s.im * ε + 2 * ((1 - ε) * ε * y⁻¹)

theorem continuousOn_hpScaledDriftJet (s : ℂ) : ContinuousOn (hpScaledDriftJet s) hpMarkedJetChart := by
  have hPt : ContinuousOn hpMarkJetPt hpMarkedJetChart := continuousOn_hpMarkJetPt.mono (fun _ h => h.1)
  have hρ : ContinuousOn (fun q : ℝ × (Entire × ℝ) =>
      (logDeriv (dslope q.2.1.val (q.2.2 : ℂ)⁻¹) ((q.2.2 : ℂ)⁻¹)).re) hpMarkedJetChart :=
    Complex.continuous_re.comp_continuousOn (continuousOn_regularLogDerivative.comp' (f := hpMarkJetPt)
      hPt (fun _ hq => hq.2))
  have hY : ContinuousOn (fun q : ℝ × (Entire × ℝ) => q.2.2) hpMarkedJetChart :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hI : ContinuousOn (fun q : ℝ × (Entire × ℝ) => q.2.2⁻¹) hpMarkedJetChart :=
    hY.inv₀ (fun _ hq => hq.1)
  have hε : ContinuousOn (fun q : ℝ × (Entire × ℝ) => q.1) hpMarkedJetChart := continuous_fst.continuousOn
  exact (((hY.const_mul (-2 * s.re)).sub
    ((((hI.pow 2).mul (hε.pow 2)).const_add 1).const_mul 2 |>.mul hρ)).add
      (hε.const_mul (2 * s.im))).add (((((continuousOn_const (c := (1 : ℝ))).sub hε).mul hε).mul hI).const_mul 2)

/-- The totalized jet is Borel on the whole state space. This allows
finite observables on entire paths to be defined before localizing. -/
theorem measurable_hpScaledDriftJet (s : ℂ) : Measurable (hpScaledDriftJet s) := by
  let E := ℝ × (Entire × ℝ)
  let y (q : E) := q.2.2
  let ε (q : E) := q.1
  let u (q : E) := (y q : ℂ)⁻¹
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have hε : Measurable ε := measurable_fst
  have hu : Measurable u := (Complex.continuous_ofReal.measurable.comp hy).inv
  have hF : Measurable (fun q : E => q.2.1) := measurable_fst.comp measurable_snd
  have h₁ : Measurable (fun q : E => deriv q.2.1.val (u q)) :=
    continuous_entire_eval.measurable.comp ((continuous_entireDeriv.measurable.comp hF).prodMk hu)
  have h₂ : Measurable (fun q : E => deriv₂ q.2.1.val (u q)) :=
    continuous_entire_eval.measurable.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).measurable.comp hF).prodMk hu)
  let ρ (q : E) := (logDeriv (dslope q.2.1.val (u q)) (u q)).re
  have hρ : Measurable ρ := by
    simp only [ρ, regularLogDerivative_eq_jetRatio]
    exact Complex.continuous_re.measurable.comp (h₂.div (h₁.const_mul 2))
  have hR := (((hy.inv.pow_const 2).mul (hε.pow_const 2)).const_add 1).const_mul 2
  have hC := (((measurable_const (a := (1 : ℝ))).sub hε).mul hε).mul hy.inv
  exact (((hy.const_mul (-2 * s.re)).sub (hR.mul hρ)).add
    (hε.const_mul (2 * s.im))).add (hC.const_mul 2)

/-- The marked finite drift is the exact chart coefficient with inverse
rank as its first parameter. The nonzero clipped coordinate fixes the sign
and identifies the actual finite rank. -/
theorem hpFinite_scaledDrift_eq_markedJet (s : ℂ) (n : ℕ) (x : W (n+1))
    (j : ZeroIndex) (hj : j.elim id id < n+1) (hx : Function.Injective x.val)
    (hNZ : signedParticle (signedCanonicalHomeomorph.symm (finiteSignedPolynomial (n+1) x)) j ≠ 0) :
    let f := finiteSignedPolynomial (n+1) x
    let y := signedParticle (signedCanonicalHomeomorph.symm f) j
    hpScaledDriftJet s (((n+1 : ℕ) : ℝ)⁻¹, f.val, y) =
      hpFiniteDrift s x.val (hpFiniteMarkedRowIndex n j) / ((n+1 : ℕ) : ℝ) := by
  dsimp only
  let i := hpFiniteMarkedRowIndex n j
  let z := scaledRow x.val i
  let N : ℝ := (n+1 : ℕ)
  have hMarked : signedParticle (signedCanonicalHomeomorph.symm (finiteSignedPolynomial (n+1) x)) j = z :=
    signedParticle_finitePolynomial_eq_marked_of_nonzero n x j hj hNZ
  have hz : z ≠ 0 := by rwa [← hMarked]
  have hRaw : x.val i ≠ 0 := by
    intro he
    exact hz (by simp [z, scaledRow, he])
  have hN : N ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos n) : 0 < N).ne'
  rw [hMarked, hpFinite_scaledDrift_eq_regularLogDerivative s x.val hx i hRaw]
  let ρ := (logDeriv (dslope (reversePolynomial (scaledRow x.val)) ((z : ℂ)⁻¹)) ((z : ℂ)⁻¹)).re
  change -2 * s.re * z - 2 * (1 + z⁻¹^2 * (N⁻¹)^2) * ρ + 2 * s.im * N⁻¹ +
      2 * ((1 - N⁻¹) * N⁻¹ * z⁻¹) =
    -2 * s.re * z - 2 * (1 + z⁻¹^2 / N^2) * ρ + 2 * s.im / N + 2 * (N-1) / (N^2 * z)
  field_simp [hN, hz]

/-- The rank-zero jet is the pre-excess signed drift at the simple mark. -/
theorem hpScaledDriftJet_zero_eq_enhanced (s : ℂ) (f : LP (1/2)) (j : ZeroIndex)
    (hNZ : signedParticle (signedCanonicalHomeomorph.symm f) j ≠ 0)
    (hS : deriv f.val.val ((signedParticle (signedCanonicalHomeomorph.symm f) j : ℂ)⁻¹) ≠ 0) :
    hpScaledDriftJet s (0, f.val, signedParticle (signedCanonicalHomeomorph.symm f) j) =
      hpEnhancedReciprocalDrift s (signedCanonicalHomeomorph.symm f) j := by
  symm
  simpa only [hpScaledDriftJet, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero, mul_one] using
    hpEnhancedReciprocalDrift_eq_regularLogDerivative s f j hNZ hS

private theorem tendstoUniformlyOn_observe_of_compactOpen {E : Type} [TopologicalSpace E]
    {pN : ℕ → Path E} {p : Path E} (hp : Tendsto pN atTop (𝓝 p))
    {U : Set E} (hU : IsOpen U) {K : Set Time} (hK : IsCompact K) (hMap : MapsTo p K U)
    {g : E → ℝ} (hg : ContinuousOn g U) :
    TendstoUniformlyOn (fun n t => g (pN n t)) (fun t => g (p t)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let D (q : E × E) := dist (g q.2) (g q.1)
  let V := (U ×ˢ U) ∩ D ⁻¹' Iio ε
  have hLeft : ContinuousOn (fun q : E × E => g q.2) (U ×ˢ U) :=
    hg.comp' (f := Prod.snd) continuous_snd.continuousOn (fun _ h => h.2)
  have hRight : ContinuousOn (fun q : E × E => g q.1) (U ×ˢ U) :=
    hg.comp' (f := Prod.fst) continuous_fst.continuousOn (fun _ h => h.1)
  have hD : ContinuousOn D (U ×ˢ U) := continuous_dist.comp_continuousOn (hLeft.prodMk hRight)
  have hV : IsOpen V := hD.isOpen_inter_preimage (hU.prod hU) isOpen_Iio
  let P (q : Path E) : Path (E × E) := q.prodMk p
  have hP : Continuous P := ContinuousMap.continuous_of_continuous_uncurry P
    (continuous_eval.prodMk (p.continuous.comp continuous_snd))
  have hAt : MapsTo (P p) K V := by
    intro t ht
    exact ⟨⟨hMap ht, hMap ht⟩, by simpa [D, P] using hε⟩
  have hEvent := (hP.continuousAt.tendsto.comp hp).eventually
    ((ContinuousMap.isOpen_setOfPred_mapsTo hK hV).mem_nhds hAt)
  exact hEvent.mono fun n hn t ht => (hn ht).2

/-- A convergent sequence of entire paths with convergent rank parameters
has uniformly convergent jet drifts on a compact prefix where the limiting
marked particles are nonzero and simple. No choice of raw finite paths is
needed. The same chart gives continuity of the limiting integrand and of
all sufficiently late approximating integrands on that prefix. -/
theorem hpScaledDriftJet_compactPrefix_of_paths (s : ℂ) (j : ZeroIndex) (T : Time)
    (pN : ℕ → Path (LP (1/2))) (p : Path (LP (1/2))) (εN : ℕ → ℝ) (ε : ℝ)
    (hP : Tendsto pN atTop (𝓝 p)) (hε : Tendsto εN atTop (𝓝 ε))
    (hChart : ∀ t ≤ T, (ε, (p t).val, signedParticle (signedCanonicalHomeomorph.symm (p t)) j) ∈
      hpMarkedJetChart) :
    let fN := fun n t => hpScaledDriftJet s
      (εN n, (pN n t).val, signedParticle (signedCanonicalHomeomorph.symm (pN n t)) j)
    let f := fun t => hpScaledDriftJet s (ε, (p t).val, signedParticle (signedCanonicalHomeomorph.symm (p t)) j)
    TendstoUniformlyOn fN f atTop (Icc 0 T) ∧
      (∀ᶠ n in atTop, ContinuousOn (fN n) (Icc 0 T)) ∧ ContinuousOn f (Icc 0 T) := by
  dsimp only
  let O : C(LP (1/2), Entire × ℝ) := ⟨fun f => (f.val, signedParticle (signedCanonicalHomeomorph.symm f) j),
    continuous_subtype_val.prodMk ((continuous_signedParticle_at_label j).comp signedCanonicalHomeomorph.symm.continuous)⟩
  let qN (n : ℕ) := (ContinuousMap.const Time (εN n)).prodMk (O.comp (pN n))
  let q := (ContinuousMap.const Time ε).prodMk (O.comp p)
  have hO : Tendsto (fun n => O.comp (pN n)) atTop (𝓝 (O.comp p)) :=
    (ContinuousMap.continuous_postcomp O).continuousAt.tendsto.comp hP
  have hQ : Tendsto qN atTop (𝓝 q) :=
    ContinuousMap.continuous_prodMk_const.continuousAt.tendsto.comp (hε.prodMk_nhds hO)
  have hMap : MapsTo q (Icc 0 T) hpMarkedJetChart := fun t ht => hChart t ht.2
  have hAll : ∀ᶠ n in atTop, MapsTo (qN n) (Icc 0 T) hpMarkedJetChart :=
    hQ.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_hpMarkedJetChart).mem_nhds hMap)
  have hc := continuousOn_hpScaledDriftJet s
  exact ⟨tendstoUniformlyOn_observe_of_compactOpen hQ isOpen_hpMarkedJetChart isCompact_Icc hMap hc,
    hAll.mono (fun n hn => hc.comp (qN n).continuous.continuousOn hn), hc.comp q.continuous.continuousOn hMap⟩

set_option maxHeartbeats 900000 in
/-- Under the simple signed labeling of Assumption 1.7, the compact-open
finite polynomial limit gives uniform compact-time convergence of the
actual rank-scaled drift to (70), before removing the excess square mass. -/
theorem tendstoUniformlyOn_hpFinite_scaledDrift (s : ℂ) (x : ∀ n, Path (W (n+1)))
    (p : Path (LP (1/2))) {roots : Time → ZeroIndex → ℝ} (hA : obeysAssumption17 p roots)
    (j : ZeroIndex) (T : Time)
    (hP : Tendsto (fun n => (finiteSignedPolynomial (n+1)).comp (x n)) atTop (𝓝 p))
    (hInj : ∀ᶠ n in atTop, ∀ t ≤ T, Function.Injective (x n t).val) :
    TendstoUniformlyOn (fun n t => hpFiniteDrift s (x n t).val (hpFiniteMarkedRowIndex n j) / ((n+1 : ℕ) : ℝ))
      (fun t => hpEnhancedReciprocalDrift s (signedCanonicalHomeomorph.symm (p t)) j) atTop (Icc 0 T) := by
  let K := Icc (0 : Time) T
  let pN (n : ℕ) := (finiteSignedPolynomial (n+1)).comp (x n)
  let y (f : LP (1/2)) := signedParticle (signedCanonicalHomeomorph.symm f) j
  let O : C(LP (1/2), Entire × ℝ) := ⟨fun f => (f.val, y f),
    continuous_subtype_val.prodMk ((continuous_signedParticle_at_label j).comp signedCanonicalHomeomorph.symm.continuous)⟩
  let ε (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)⁻¹
  let qN (n : ℕ) := (ContinuousMap.const Time (ε n)).prodMk (O.comp (pN n))
  let q := (ContinuousMap.const Time (0 : ℝ)).prodMk (O.comp p)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Nat.cast_add, Nat.cast_one, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hO : Tendsto (fun n => O.comp (pN n)) atTop (𝓝 (O.comp p)) :=
    (ContinuousMap.continuous_postcomp O).continuousAt.tendsto.comp hP
  have hQ : Tendsto qN atTop (𝓝 q) :=
    ContinuousMap.continuous_prodMk_const.continuousAt.tendsto.comp (hε.prodMk_nhds hO)
  have hYZ (t : Time) : y (p t) ≠ 0 := by
    change signedParticle (signedCanonicalHomeomorph.symm (p t)) j ≠ 0
    rw [signedParticle_eq_inv_labelsSignedZeros (hA.1 t) j]
    exact inv_ne_zero (label_ne_zero_of_labelsSignedZeros (hA.1 t) j)
  have hYsimple (t : Time) : deriv (p t).val.val ((y (p t) : ℂ)⁻¹) ≠ 0 := by
    change deriv (p t).val.val ((signedParticle (signedCanonicalHomeomorph.symm (p t)) j : ℂ)⁻¹) ≠ 0
    rw [signedParticle_eq_inv_labelsSignedZeros (hA.1 t) j, Complex.ofReal_inv, inv_inv]
    exact (hA.1 t).2.2.2.2.2 j
  have hMap : MapsTo q K hpMarkedJetChart := fun t _ => ⟨hYZ t, hYsimple t⟩
  have hAll : ∀ᶠ n in atTop, MapsTo (qN n) K hpMarkedJetChart :=
    hQ.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_hpMarkedJetChart).mem_nhds hMap)
  have hLim := tendstoUniformlyOn_observe_of_compactOpen hQ isOpen_hpMarkedJetChart
    (isCompact_Icc : IsCompact K) hMap (continuousOn_hpScaledDriftJet s)
  have hF : ∀ᶠ n in atTop, EqOn (fun t => hpScaledDriftJet s (qN n t))
      (fun t => hpFiniteDrift s (x n t).val (hpFiniteMarkedRowIndex n j) / ((n+1 : ℕ) : ℝ)) K := by
    filter_upwards [hAll, hInj, eventually_hpFiniteMarkedRowIndex_in_rank j] with n hn hi hRank t ht
    exact hpFinite_scaledDrift_eq_markedJet s n (x n t) j hRank (hi t ht.2) (hn ht).1
  apply (hLim.congr hF).congr_right
  intro t ht
  exact hpScaledDriftJet_zero_eq_enhanced s (p t) j (hYZ t) (hYsimple t)

end GLNSpde
