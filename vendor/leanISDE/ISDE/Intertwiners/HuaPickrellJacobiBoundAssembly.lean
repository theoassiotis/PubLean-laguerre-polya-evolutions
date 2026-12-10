import ISDE.Intertwiners.HuaPickrellJacobiEndpoint

/-! The three angular regions in Szegő's Jacobi endpoint estimate.
The interior estimate uses the Sonin gauge. The endpoint estimates concern
the normalized polynomial. Geometric comparisons give the regularized
bound used by Golinskii (5) for all signs of the two exponents. -/

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

namespace ISDE

private def jacobiRegularizedLeft (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sqrt (1 - Real.cos θ) + 1 / (n : ℝ)

private theorem sqrt_one_sub_cos_half {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    Real.sqrt (1 - Real.cos θ) = Real.sqrt 2 * Real.sin (θ / 2) := by
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs, abs_of_nonneg hs]

private theorem jacobiRegularized_reflect (n : ℕ) (θ : ℝ) :
    jacobiRegularizedLeft n (Real.pi - θ) = Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ) := by
  unfold jacobiRegularizedLeft
  rw [Real.cos_pi_sub, sub_neg_eq_add]

private theorem sinHalf_reflect (θ : ℝ) : Real.sin ((Real.pi - θ) / 2) = Real.cos (θ / 2) := by
  rw [sub_div, Real.sin_pi_div_two_sub]

private def jacobiGeometryConstant (d : ℝ) : ℝ := 3 + d + Real.pi / d

private theorem jacobiGeometryConstant_ge_one {d : ℝ} (hd : 0 < d) :
    1 ≤ jacobiGeometryConstant d := by
  unfold jacobiGeometryConstant
  have h : 0 ≤ Real.pi / d := div_nonneg Real.pi_pos.le hd.le
  linarith

private theorem sqrt_two_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  constructor
  · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  · exact (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)

private theorem jacobiRegularized_interior (n : ℕ) (hn : 0 < n) {d θ : ℝ} (hd : 0 < d)
    (hθ : θ ∈ Icc 0 Real.pi) (hmin : d / (n : ℝ) ≤ θ) :
    0 < Real.sin (θ / 2) ∧ Real.sin (θ / 2) ≤ jacobiRegularizedLeft n θ ∧
      jacobiRegularizedLeft n θ ≤ jacobiGeometryConstant d * Real.sin (θ / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθp : 0 < θ := (div_pos hd hn').trans_le hmin
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by linarith [hθ.2, Real.pi_pos])
  have hlin : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
    convert h using 1
    ring
  have hrecip : 1 / (n : ℝ) ≤ (Real.pi / d) * Real.sin (θ / 2) := by
    have ht : θ ≤ Real.pi * Real.sin (θ / 2) := by
      simpa only [mul_comm (Real.sin (θ / 2)) Real.pi] using (div_le_iff₀ Real.pi_pos).mp hlin
    calc
      _ ≤ (Real.pi * Real.sin (θ / 2)) / d := (le_div_iff₀ hd).mpr (by
        calc
          _ = d / (n : ℝ) := by ring
          _ ≤ _ := hmin.trans ht)
      _ = _ := by ring
  refine ⟨hs, ?_, ?_⟩
  · unfold jacobiRegularizedLeft
    rw [sqrt_one_sub_cos_half hθ]
    exact (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right sqrt_two_bounds.1 hs.le : _ ≤ _).trans
      (le_add_of_nonneg_right (by positivity))
  · unfold jacobiRegularizedLeft jacobiGeometryConstant
    rw [sqrt_one_sub_cos_half hθ]
    calc
      _ ≤ 2 * Real.sin (θ / 2) + (Real.pi / d) * Real.sin (θ / 2) :=
        add_le_add (mul_le_mul_of_nonneg_right sqrt_two_bounds.2 hs.le) hrecip
      _ = (2 + Real.pi / d) * Real.sin (θ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hs.le

private theorem jacobiRegularized_near (n : ℕ) (hn : 0 < n) {d θ : ℝ} (hd : 0 < d)
    (hθ : θ ∈ Icc 0 Real.pi) (hmax : θ ≤ d / (n : ℝ)) :
    1 / (n : ℝ) ≤ jacobiRegularizedLeft n θ ∧
      jacobiRegularizedLeft n θ ≤ jacobiGeometryConstant d * (1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨le_add_of_nonneg_left (Real.sqrt_nonneg _), ?_⟩
  unfold jacobiRegularizedLeft jacobiGeometryConstant
  rw [sqrt_one_sub_cos_half hθ]
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsin : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith [hθ.1])
  have hp : 0 ≤ Real.pi / d := div_nonneg Real.pi_pos.le hd.le
  calc
    _ ≤ 2 * Real.sin (θ / 2) + 1 / (n : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right sqrt_two_bounds.2 hs) le_rfl
    _ ≤ (d + 1) * (1 / (n : ℝ)) := by
      have h : d / (n : ℝ) + 1 / (n : ℝ) = (d + 1) * (1 / (n : ℝ)) := by ring
      rw [← h]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem jacobiRegularized_far (n : ℕ) (hn : 0 < n) {d θ : ℝ} (hd : 0 < d)
    (hθ : θ ∈ Icc 0 Real.pi) (hmin : Real.pi / 2 ≤ θ) :
    1 ≤ jacobiRegularizedLeft n θ ∧ jacobiRegularizedLeft n θ ≤ jacobiGeometryConstant d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcos : Real.cos θ ≤ 0 := by
    have ht : Real.pi / 2 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    simpa only [Real.cos_pi_div_two] using Real.strictAntiOn_cos.antitoneOn ht hθ hmin
  have hL : 1 ≤ Real.sqrt (1 - Real.cos θ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 1 - Real.cos θ by linarith)
  refine ⟨hL.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  have hU : Real.sqrt (1 - Real.cos θ) ≤ 2 :=
    (Real.sqrt_le_sqrt (by linarith [Real.neg_one_le_cos θ] : 1 - Real.cos θ ≤ 2)).trans sqrt_two_bounds.2
  have hR : 1 / (n : ℝ) ≤ 1 := (div_le_one hn').mpr hN
  have hD : (3 : ℝ) ≤ jacobiGeometryConstant d := by
    unfold jacobiGeometryConstant
    have hp : 0 ≤ Real.pi / d := div_nonneg Real.pi_pos.le hd.le
    linarith
  exact (add_le_add hU hR).trans (by linarith)

private theorem rpow_le_regularized {u v D : ℝ} (hu : 0 < u) (hD : 1 ≤ D)
    (hl : u ≤ v) (hh : v ≤ D * u) (r : ℝ) : u^r ≤ D^|r| * v^r := by
  have hv : 0 < v := hu.trans_le hl
  have hD' : 0 < D := lt_of_lt_of_le zero_lt_one hD
  by_cases hr : 0 ≤ r
  · calc
      _ ≤ v^r := Real.rpow_le_rpow hu.le hl hr
      _ ≤ _ := by
        have h : 1 ≤ D^|r| := Real.one_le_rpow hD (abs_nonneg _)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv.le _)
  · have hr' : r < 0 := lt_of_not_ge hr
    have hdiv : v / D ≤ u := (div_le_iff₀ hD').mpr (by simpa only [mul_comm] using hh)
    calc
      _ ≤ (v / D)^r := Real.rpow_le_rpow_of_nonpos (div_pos hv hD') hdiv hr'.le
      _ = _ := by
        rw [Real.div_rpow hv.le hD'.le, abs_of_neg hr', Real.rpow_neg hD'.le,
          div_eq_mul_inv, mul_comm]

private theorem unweight_jacobi_gauge {p u v a b B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : |u^a * v^b * p| ≤ B) : |p| ≤ B * u^(-a) * v^(-b) := by
  have hU : 0 < u^a := Real.rpow_pos_of_pos hu _
  have hV : 0 < v^b := Real.rpow_pos_of_pos hv _
  have h' : u^a * v^b * |p| ≤ B := by
    simpa only [abs_mul, abs_of_nonneg hU.le, abs_of_nonneg hV.le] using h
  rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le]
  calc
    |p| = |p| * ((u^a * (u^a)⁻¹) * (v^b * (v^b)⁻¹)) := by simp [hU.ne', hV.ne']
    _ = (u^a * v^b * |p|) * (u^a)⁻¹ * (v^b)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr hU.le)) (inv_nonneg.mpr hV.le)

private theorem regularize_jacobi_ungauged {p B u v L R D a b : ℝ} (hB : 0 ≤ B)
    (hu : 0 < u) (hv : 0 < v) (hD : 1 ≤ D)
    (hL₁ : u ≤ L) (hL₂ : L ≤ D * u) (hR₁ : v ≤ R) (hR₂ : R ≤ D * v)
    (h : |p| ≤ B * u^(-a) * v^(-b)) :
    |p| ≤ (B * (D^|a| * D^|b|)) * L^(-a) * R^(-b) := by
  have hU : u^(-a) ≤ D^|a| * L^(-a) := by
    simpa only [abs_neg] using rpow_le_regularized hu hD hL₁ hL₂ (-a)
  have hV : v^(-b) ≤ D^|b| * R^(-b) := by
    simpa only [abs_neg] using rpow_le_regularized hv hD hR₁ hR₂ (-b)
  have hBR : 0 ≤ B * (D^|a| * L^(-a)) :=
    mul_nonneg hB (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hD) _)
      (Real.rpow_nonneg (hu.le.trans hL₁) _))
  calc
    _ ≤ B * u^(-a) * v^(-b) := h
    _ ≤ (B * (D^|a| * L^(-a))) * (D^|b| * R^(-b)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hU hB) hV (Real.rpow_nonneg hv.le _) hBR
    _ = _ := by ring

private theorem jacobiRegularizedLeft_pos (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    0 < jacobiRegularizedLeft n θ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold jacobiRegularizedLeft
  positivity

private def jacobiGeometryPower (α β d : ℝ) : ℝ :=
  (jacobiGeometryConstant d)^|α + 1 / 2| * (jacobiGeometryConstant d)^|β + 1 / 2|

private theorem jacobiGeometryPower_nonneg (α β : ℝ) {d : ℝ} (hd : 0 < d) :
    0 ≤ jacobiGeometryPower α β d := by
  unfold jacobiGeometryPower
  have hD : 0 ≤ jacobiGeometryConstant d := zero_le_one.trans (jacobiGeometryConstant_ge_one hd)
  exact mul_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg hD _)

private theorem jacobi_angle_bound (α β : ℝ) (p : ℝ[X]) (n : ℕ) (hn : 0 < n)
    {d : ℝ} (hd : 0 < d) (hcut : d / (n : ℝ) ≤ Real.pi / 2)
    {CM CL CR : ℝ} (hCM : 0 ≤ CM) (hCL : 0 ≤ CL) (hCR : 0 ≤ CR)
    (hMid : ∀ θ ∈ Icc (d / (n : ℝ)) (Real.pi - d / (n : ℝ)),
      |szegoJacobiAngularValue α β p θ| ≤ CM)
    (hLeft : ∀ θ ∈ Icc 0 (d / (n : ℝ)), |p.eval (Real.cos θ)| ≤ CL * (n : ℝ)^(α + 1 / 2))
    (hRight : ∀ θ ∈ Icc (Real.pi - d / (n : ℝ)) Real.pi,
      |p.eval (Real.cos θ)| ≤ CR * (n : ℝ)^(β + 1 / 2))
    {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    |p.eval (Real.cos θ)| ≤ ((CM + CL + CR) * jacobiGeometryPower α β d) *
      (jacobiRegularizedLeft n θ)^(-(α + 1 / 2)) *
      (jacobiRegularizedLeft n (Real.pi - θ))^(-(β + 1 / 2)) := by
  let a := α + 1 / 2
  let b := β + 1 / 2
  let L := jacobiRegularizedLeft n θ
  let R := jacobiRegularizedLeft n (Real.pi - θ)
  let D := jacobiGeometryConstant d
  have hD := jacobiGeometryConstant_ge_one hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ' : Real.pi - θ ∈ Icc 0 Real.pi := ⟨sub_nonneg.mpr hθ.2, by linarith [hθ.1]⟩
  have hPosL : 0 ≤ L^(-a) := Real.rpow_nonneg (jacobiRegularizedLeft_pos n hn θ).le _
  have hPosR : 0 ≤ R^(-b) := Real.rpow_nonneg (jacobiRegularizedLeft_pos n hn (Real.pi - θ)).le _
  have hPow : ∀ t : ℝ, (n : ℝ)^t = (1 / (n : ℝ))^(-t) := by
    intro t
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, neg_neg]
  have hPromote (B : ℝ) (hB : B ≤ CM + CL + CR)
      (hb : |p.eval (Real.cos θ)| ≤ (B * (D^|a| * D^|b|)) * L^(-a) * R^(-b)) :
      |p.eval (Real.cos θ)| ≤ ((CM + CL + CR) * jacobiGeometryPower α β d) *
        L^(-a) * R^(-b) := by
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (jacobiGeometryPower_nonneg α β hd)) hPosL) hPosR
  by_cases hL : θ ≤ d / (n : ℝ)
  · have hR' : Real.pi / 2 ≤ Real.pi - θ := by linarith
    obtain ⟨h₁, h₂⟩ := jacobiRegularized_near n hn hd hθ hL
    obtain ⟨h₃, h₄⟩ := jacobiRegularized_far n hn hd hθ' hR'
    have hp : |p.eval (Real.cos θ)| ≤ CL * (1 / (n : ℝ))^(-a) * (1 : ℝ)^(-b) := by
      rw [← hPow, Real.one_rpow, mul_one]
      exact hLeft θ ⟨hθ.1, hL⟩
    apply hPromote CL (by linarith)
    apply regularize_jacobi_ungauged hCL (div_pos zero_lt_one hn') zero_lt_one hD h₁ h₂ h₃ ?_ hp
    simpa only [mul_one] using h₄
  by_cases hR : Real.pi - d / (n : ℝ) ≤ θ
  · have hL' : Real.pi / 2 ≤ θ := by linarith
    have hR' : Real.pi - θ ≤ d / (n : ℝ) := by linarith
    obtain ⟨h₁, h₂⟩ := jacobiRegularized_far n hn hd hθ hL'
    obtain ⟨h₃, h₄⟩ := jacobiRegularized_near n hn hd hθ' hR'
    have hp : |p.eval (Real.cos θ)| ≤ CR * (1 : ℝ)^(-a) * (1 / (n : ℝ))^(-b) := by
      rw [← hPow, Real.one_rpow, mul_one]
      exact hRight θ ⟨hR, hθ.2⟩
    apply hPromote CR (by linarith)
    apply regularize_jacobi_ungauged hCR zero_lt_one (div_pos zero_lt_one hn') hD h₁ ?_ h₃ h₄ hp
    simpa only [mul_one] using h₂
  · have hLeft' : d / (n : ℝ) ≤ θ := (lt_of_not_ge hL).le
    have hRight' : d / (n : ℝ) ≤ Real.pi - θ := by linarith [lt_of_not_ge hR]
    obtain ⟨hU, h₁, h₂⟩ := jacobiRegularized_interior n hn hd hθ hLeft'
    obtain ⟨hV, h₃, h₄⟩ := jacobiRegularized_interior n hn hd hθ' hRight'
    rw [sinHalf_reflect θ] at hV h₃ h₄
    have hGa : |Real.sin (θ / 2)^a * Real.cos (θ / 2)^b * p.eval (Real.cos θ)| ≤ CM :=
      hMid θ ⟨hLeft', (lt_of_not_ge hR).le⟩
    apply hPromote CM (by linarith)
    exact regularize_jacobi_ungauged hCM hU hV hD h₁ h₂ h₃ h₄ (unweight_jacobi_gauge hU hV hGa)

private theorem fixed_degree_regularized_jacobi_bound (α β : ℝ) (p : ℝ[X]) (n : ℕ)
    (hn : 0 < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      |p.eval x| ≤ B * (Real.sqrt (1 - x) + 1 / (n : ℝ))^(-(α + 1 / 2)) *
        (Real.sqrt (1 + x) + 1 / (n : ℝ))^(-(β + 1 / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let L (x : ℝ) := Real.sqrt (1 - x) + 1 / (n : ℝ)
  let R (x : ℝ) := Real.sqrt (1 + x) + 1 / (n : ℝ)
  let F (x : ℝ) := |L x^(α + 1 / 2) * R x^(β + 1 / 2) * p.eval x|
  have hL (x : ℝ) : 0 < L x := by unfold L; positivity
  have hR (x : ℝ) : 0 < R x := by unfold R; positivity
  have hLC : Continuous L := by unfold L; fun_prop
  have hRC : Continuous R := by unfold R; fun_prop
  have hF : Continuous F :=
    (((hLC.rpow_const (fun x => Or.inl (hL x).ne')).mul
      (hRC.rpow_const (fun x => Or.inl (hR x).ne'))).mul p.continuous).abs
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hF.continuousOn
  refine ⟨F x₀, abs_nonneg _, fun x hx => ?_⟩
  exact unweight_jacobi_gauge (hL x) (hR x) (hmax hx)

/-- The regularized Jacobi bound follows from the interior Sonin estimate and the
polynomial size bounds in the two inverse-degree windows. Any finite set of early
positive ranks is absorbed by compactness. -/
theorem jacobiEndpointBound_of_angular_regions (α β : ℝ) (P : ℕ → ℝ[X])
    {d : ℝ} (hd : 0 < d) (N : ℕ) {CM CL CR : ℝ}
    (hCM : 0 ≤ CM) (hCL : 0 ≤ CL) (hCR : 0 ≤ CR)
    (hMid : ∀ (n : ℕ), N ≤ n → 0 < n → ∀ θ ∈ Icc (d / (n : ℝ)) (Real.pi - d / (n : ℝ)),
      |szegoJacobiAngularValue α β (P n) θ| ≤ CM)
    (hLeft : ∀ (n : ℕ), N ≤ n → 0 < n → ∀ θ ∈ Icc 0 (d / (n : ℝ)),
      |(P n).eval (Real.cos θ)| ≤ CL * (n : ℝ)^(α + 1 / 2))
    (hRight : ∀ (n : ℕ), N ≤ n → 0 < n → ∀ θ ∈ Icc (Real.pi - d / (n : ℝ)) Real.pi,
      |(P n).eval (Real.cos θ)| ≤ CR * (n : ℝ)^(β + 1 / 2)) :
    JacobiEndpointBound α β P := by
  let B₀ := (CM + CL + CR) * jacobiGeometryPower α β d
  have hB₀ : 0 ≤ B₀ := mul_nonneg (by linarith) (jacobiGeometryPower_nonneg α β hd)
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * d / Real.pi)
  let M := max N m
  have hFin (n : ℕ) (hn : 0 < n) := fixed_degree_regularized_jacobi_bound α β (P n) n hn
  choose B hB hBin using hFin
  let E (n : ℕ) : ℝ := if hn : 0 < n then B n hn else 0
  have hE (n : ℕ) : 0 ≤ E n := by
    unfold E
    split_ifs with hn
    · exact hB n hn
    · exact le_rfl
  let C := (∑ n ∈ Finset.range M, E n) + B₀
  have hSum : 0 ≤ ∑ n ∈ Finset.range M, E n := Finset.sum_nonneg fun n _ => hE n
  refine ⟨C, add_nonneg hSum hB₀, fun n hn x hx => ?_⟩
  rw [show -α - 1 / 2 = -(α + 1 / 2) by ring, show -β - 1 / 2 = -(β + 1 / 2) by ring]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ (Real.sqrt (1 - x) + 1 / (n : ℝ))^(-(α + 1 / 2)) := by positivity
  have hR : 0 ≤ (Real.sqrt (1 + x) + 1 / (n : ℝ))^(-(β + 1 / 2)) := by positivity
  have hPromote {B' : ℝ} (hBC : B' ≤ C)
      (h : |(P n).eval x| ≤ B' * (Real.sqrt (1 - x) + 1 / (n : ℝ))^(-(α + 1 / 2)) *
        (Real.sqrt (1 + x) + 1 / (n : ℝ))^(-(β + 1 / 2))) :
      |(P n).eval x| ≤ C * (Real.sqrt (1 - x) + 1 / (n : ℝ))^(-(α + 1 / 2)) *
        (Real.sqrt (1 + x) + 1 / (n : ℝ))^(-(β + 1 / 2)) :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hL) hR)
  by_cases hNM : n < M
  · have hLE : E n ≤ ∑ j ∈ Finset.range M, E j :=
      Finset.single_le_sum (fun j _ => hE j) (Finset.mem_range.mpr hNM)
    apply hPromote (hLE.trans (le_add_of_nonneg_right hB₀))
    simpa only [E, dite_eq_left hn] using hBin n hn x hx
  · have hMN : M ≤ n := Nat.le_of_not_gt hNM
    have hNN : N ≤ n := (le_max_left _ _).trans hMN
    have hmN : (m : ℝ) ≤ n := by exact_mod_cast (le_max_right N m).trans hMN
    have hcut : d / (n : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hn').mpr
      have h := (div_le_iff₀ Real.pi_pos).mp (hm.trans hmN)
      linarith [mul_comm (n : ℝ) Real.pi]
    let θ := Real.arccos x
    have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
    have hc : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have h := jacobi_angle_bound α β (P n) n hn hd hcut hCM hCL hCR
      (hMid n hNN hn) (hLeft n hNN hn) (hRight n hNN hn) hθ
    apply hPromote (le_add_of_nonneg_left hSum)
    rw [jacobiRegularized_reflect, jacobiRegularizedLeft, hc] at h
    exact h

end ISDE
