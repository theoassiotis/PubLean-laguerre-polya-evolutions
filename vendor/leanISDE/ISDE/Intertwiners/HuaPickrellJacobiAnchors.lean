import ISDE.Intertwiners.HuaPickrellJacobiSonin
import ISDE.Intertwiners.HuaPickrellJacobiNormalization

/-! Conversion of the finite Jacobi endpoint estimates to the two
anchors of Szegő's Sonin argument. -/

open Set Polynomial

namespace ISDE

private theorem rpow_le_max_of_mem_Icc {x l u : ℝ} (hl : 0 < l)
    (hx : x ∈ Icc l u) (a : ℝ) : x^a ≤ max (l^a) (u^a) := by
  by_cases ha : 0 ≤ a
  · exact (Real.rpow_le_rpow (hl.le.trans hx.1) hx.2 ha).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hl hx.1 (le_of_not_ge ha)).trans (le_max_left _ _)

/-- Uniform gauge and logarithmic derivative estimates at angular
distance `d/n` from the left endpoint. -/
theorem exists_szegoJacobiGauge_left_bounds (α β d : ℝ) (hd : 0 < d) :
    ∃ G R : ℝ, 0 ≤ G ∧ 0 ≤ R ∧ ∀ (n : ℝ), 0 < n → d/n ≤ Real.pi/2 →
      0 ≤ szegoJacobiGauge α β (d/n) ∧
      szegoJacobiGauge α β (d/n) ≤ G*n^(-(α+1/2)) ∧
      |szegoJacobiGaugeRate α β (d/n)| ≤ R*n := by
  let a := α+1/2
  let b := β+1/2
  let Ga := max ((d/Real.pi)^a) ((d/2)^a)
  let Gb := max ((1/2:ℝ)^b) 1
  let R := |a| *Real.pi/(2*d) + |b| *Real.pi/(2*d)
  have hGa : 0 ≤ Ga := le_trans (by positivity : 0 ≤ (d/Real.pi)^a) (le_max_left _ _)
  have hGb : 0 ≤ Gb := zero_le_one.trans (le_max_right _ _)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨Ga*Gb, R, mul_nonneg hGa hGb, hR, fun n hn hCut => ?_⟩
  let t := d/n/2
  let S := Real.sin t
  let C := Real.cos t
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ Real.pi/4 := by dsimp [t]; linarith
  have hSL : d/Real.pi ≤ n*S := by
    have h := Real.mul_le_sin ht.le (by linarith [Real.pi_pos] : t ≤ Real.pi/2)
    have he : 2/Real.pi*t = (d/Real.pi)/n := by dsimp [t]; ring
    rw [he] at h
    have hh : d/Real.pi ≤ S*n := (div_le_iff₀ hn).mp h
    rwa [mul_comm S n] at hh
  have hS : 0 < S := pos_of_mul_pos_right ((div_pos hd Real.pi_pos).trans_le hSL) hn.le
  have hSU : n*S ≤ d/2 := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le ht.le) hn.le
    change n*S ≤ n*(d/n/2) at h
    rwa [show n*(d/n/2) = d/2 by field_simp] at h
  have hCL : 1/2 ≤ C := by
    have hs : (1:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h := Real.cos_le_cos_of_nonneg_of_le_pi ht.le (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi) ht'
    rw [Real.cos_pi_div_four] at h
    linarith
  have hC : 0 < C := by linarith
  have hCU : C ≤ 1 := Real.cos_le_one t
  have hA : S^a ≤ Ga*n^(-a) := by
    have h := rpow_le_max_of_mem_Icc (div_pos hd Real.pi_pos) ⟨hSL, hSU⟩ a
    calc
      S^a = (n*S)^a * n^(-a) := by
        rw [Real.mul_rpow hn.le hS.le, Real.rpow_neg hn.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hn a)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le _)
  have hB : C^b ≤ Gb := by
    simpa only [Real.one_rpow, Gb] using
      rpow_le_max_of_mem_Icc (by norm_num : (0:ℝ) < 1/2) ⟨hCL, hCU⟩ b
  have hGauge : S^a*C^b ≤ Ga*Gb*n^(-a) := by
    calc
      _ ≤ (Ga*n^(-a))*Gb := mul_le_mul hA hB (Real.rpow_nonneg hC.le _) (by positivity)
      _ = _ := by ring
  have h₁ : |a| *C/(2*S) ≤ |a| *Real.pi/(2*d)*n := by
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).mpr
    have h : d ≤ Real.pi*(n*S) := by
      simpa only [mul_comm (Real.pi) (n*S)] using (div_le_iff₀ Real.pi_pos).mp hSL
    calc
      |a| *C ≤ |a| := by simpa using mul_le_mul_of_nonneg_left hCU (abs_nonneg a)
      _ = (|a|/d)*d := by field_simp
      _ ≤ (|a|/d)*(Real.pi*(n*S)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have h₂ : |b| *S/(2*C) ≤ |b| *Real.pi/(2*d)*n := by
    have hDn : 2*d ≤ Real.pi*n := by
      have h := (div_le_iff₀ hn).mp hCut
      linarith
    apply (div_le_iff₀ (by positivity : 0 < 2*C)).mpr
    calc
      |b| *S ≤ |b| := by simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one t) (abs_nonneg b)
      _ = (|b|/(2*d))*(2*d) := by field_simp
      _ ≤ (|b|/(2*d))*(Real.pi*n) := mul_le_mul_of_nonneg_left hDn (by positivity)
      _ ≤ (|b|/(2*d))*(Real.pi*n)*(2*C) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  change 0 ≤ S^a*C^b ∧ S^a*C^b ≤ Ga*Gb*n^(-a) ∧
    |a*C/(2*S) - b*S/(2*C)| ≤ R*n
  refine ⟨by positivity, hGauge, ?_⟩
  calc
    _ ≤ |a*C/(2*S)|+|b*S/(2*C)| := abs_sub _ _
    _ = |a| *C/(2*S) + |b| *S/(2*C) := by
      simp only [abs_div, abs_mul, abs_of_pos hC, abs_of_pos hS,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by unfold R; ring)

private theorem szegoJacobiGauge_reflect (α β θ : ℝ) :
    szegoJacobiGauge α β (Real.pi-θ) = szegoJacobiGauge β α θ := by
  rw [szegoJacobiGauge, szegoJacobiGauge,
    show (Real.pi-θ)/2 = Real.pi/2-θ/2 by ring, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub, mul_comm]

private theorem szegoJacobiGaugeRate_reflect (α β θ : ℝ) :
    szegoJacobiGaugeRate α β (Real.pi-θ) = -szegoJacobiGaugeRate β α θ := by
  rw [szegoJacobiGaugeRate, szegoJacobiGaugeRate,
    show (Real.pi-θ)/2 = Real.pi/2-θ/2 by ring, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub, neg_sub]

/-- Once the normalized Jacobi polynomial and derivative attain their
endpoint orders, its angular value and slope have the Sonin anchor orders. -/
private theorem szegoJacobiAnchor_of_bounds {α β t n d G R A B : ℝ} {P : ℝ[X]}
    (hn : 0 < n) (hd : 0 ≤ d) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hg₀ : 0 ≤ szegoJacobiGauge α β t)
    (hg : szegoJacobiGauge α β t ≤ G*n^(-(α+1/2)))
    (hr : |szegoJacobiGaugeRate α β t| ≤ R*n) (hs : |Real.sin t| ≤ d/n)
    (hp : |P.eval (Real.cos t)| ≤ A*n^(α+1/2))
    (hp' : |P.derivative.eval (Real.cos t)| ≤ B*n^(α+1/2+2)) :
    |szegoJacobiAngularValue α β P t| ≤ G*A ∧
      |szegoJacobiAngularSlope α β P t| ≤ G*(R*A+d*B)*n := by
  let a := α+1/2
  have hprod : n^(-a)*n^a = 1 := by rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
  have htwo : n^(a+2) = n^a*n^2 := by rw [Real.rpow_add hn, Real.rpow_two]
  refine ⟨?_, ?_⟩
  · rw [szegoJacobiAngularValue, abs_mul, abs_of_nonneg hg₀]
    calc
      _ ≤ (G*n^(-a))*(A*n^a) := mul_le_mul hg hp (abs_nonneg _) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, hprod, mul_one]
  · rw [szegoJacobiAngularSlope, abs_mul, abs_of_nonneg hg₀]
    calc
      _ ≤ szegoJacobiGauge α β t *
          (|szegoJacobiGaugeRate α β t * P.eval (Real.cos t)| +
            |Real.sin t * P.derivative.eval (Real.cos t)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hg₀
      _ ≤ (G*n^(-a))*((R*n)*(A*n^a) + (d/n)*(B*n^(a+2))) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul hg (add_le_add (mul_le_mul hr hp (abs_nonneg _) (by positivity))
          (mul_le_mul hs hp' (abs_nonneg _) (by positivity))) (by positivity) (by positivity)
      _ = G*(R*A+d*B)*n := by
        rw [htwo, show (d/n)*(B*(n^a*n^2)) = d*B*n^a*n by field_simp]
        calc
          _ = G*((R*A+d*B)*n)*(n^(-a)*n^a) := by ring
          _ = _ := by rw [hprod, mul_one]; ring

/-- The checked endpoint estimates yield uniform transformed value and
slope bounds at both trimmed interval endpoints. -/
theorem exists_szegoJacobiAngularAnchor_bounds (α β d : ℝ) (hd : 0 < d)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ G R : ℝ, 0 ≤ G ∧ 0 ≤ R ∧ ∀ (n : ℝ) (P : ℝ[X]),
      0 < n → d/n ≤ Real.pi/2 →
      (∀ side : Bool,
        let θ := if side then Real.pi-d/n else d/n
        let e := (if side then β else α)+1/2
        |P.eval (Real.cos θ)| ≤ A*n^e ∧ |P.derivative.eval (Real.cos θ)| ≤ B*n^(e+2)) →
      ∀ side : Bool,
        let θ := if side then Real.pi-d/n else d/n
        |szegoJacobiAngularValue α β P θ| ≤ G ∧ |szegoJacobiAngularSlope α β P θ| ≤ R*n := by
  obtain ⟨gL, RL, hgL, hRL, hL⟩ := exists_szegoJacobiGauge_left_bounds α β d hd
  obtain ⟨gR, RR, hgR, hRR, hR⟩ := exists_szegoJacobiGauge_left_bounds β α d hd
  refine ⟨max (gL*A) (gR*A), max (gL*(RL*A+d*B)) (gR*(RR*A+d*B)),
    le_trans (by positivity) (le_max_left _ _), le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro n P hn hdn hp side
  have hSin : |Real.sin (d/n)| ≤ d/n := by
    simpa only [abs_of_nonneg (div_nonneg hd.le hn.le)] using
      (Real.abs_sin_le_abs (x := d/n))
  cases side
  · obtain ⟨hg₀, hg, hr⟩ := hL n hn hdn
    obtain ⟨hv, hs⟩ := szegoJacobiAnchor_of_bounds hn hd.le hgL hRL hg₀ hg hr hSin
      (hp false).1 (hp false).2
    exact ⟨hv.trans (le_max_left _ _), hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)⟩
  · obtain ⟨hg₀, hg, hr⟩ := hR n hn hdn
    change |szegoJacobiAngularValue α β P (Real.pi-d/n)| ≤ _ ∧
      |szegoJacobiAngularSlope α β P (Real.pi-d/n)| ≤ _
    have hpR := hp true
    change |P.eval (Real.cos (Real.pi-d/n))| ≤ A*n^(β+1/2) ∧
      |P.derivative.eval (Real.cos (Real.pi-d/n))| ≤ B*n^(β+1/2+2) at hpR
    have hV : |szegoJacobiAngularValue α β P (Real.pi-d/n)| ≤ gR*A := by
      rw [szegoJacobiAngularValue, szegoJacobiGauge_reflect, abs_mul, abs_of_nonneg hg₀]
      calc
        _ ≤ (gR*n^(-(β+1/2)))*(A*n^(β+1/2)) :=
          mul_le_mul hg hpR.1 (abs_nonneg _) (by positivity)
        _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero, mul_one]
    refine ⟨hV.trans (le_max_right _ _), ?_⟩
    rw [szegoJacobiAngularSlope, szegoJacobiGauge_reflect, szegoJacobiGaugeRate_reflect,
      Real.sin_pi_sub, abs_mul, abs_of_nonneg hg₀]
    have hA' : n^(-(β+1/2))*n^(β+1/2) = 1 := by
      rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
    calc
      _ ≤ szegoJacobiGauge β α (d/n) *
          (|(-szegoJacobiGaugeRate β α (d/n))*P.eval (Real.cos (Real.pi-d/n))| +
            |Real.sin (d/n)*P.derivative.eval (Real.cos (Real.pi-d/n))|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hg₀
      _ ≤ (gR*n^(-(β+1/2)))*((RR*n)*(A*n^(β+1/2)) + (d/n)*(B*n^(β+1/2+2))) := by
        rw [abs_mul, abs_mul, abs_neg]
        exact mul_le_mul hg (add_le_add (mul_le_mul hr hpR.1 (abs_nonneg _) (by positivity))
          (mul_le_mul hSin hpR.2 (abs_nonneg _) (by positivity))) (by positivity) (by positivity)
      _ = gR*(RR*A+d*B)*n := by
        rw [Real.rpow_add hn (β+1/2) 2, Real.rpow_two,
          show (d/n)*(B*(n^(β+1/2)*n^2)) = d*B*n^(β+1/2)*n by field_simp]
        calc
          _ = gR*((RR*A+d*B)*n)*(n^(-(β+1/2))*n^(β+1/2)) := by ring
          _ = _ := by rw [hA', mul_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le

/-- Szegő's interior bound follows from the endpoint value and
derivative orders of the normalized Jacobi sequence. -/
theorem exists_szegoJacobiAngularInterior_bound {α β A B : ℝ} {P : ℕ → ℝ[X]}
    (hα : α^2 = 1/4) (hA : 0 ≤ A) (hB : 0 ≤ B) {N : ℕ}
    (hP : ∀ n : ℕ, N ≤ n → SatisfiesJacobiDifferentialEquation n α β (P n))
    (h₀ : ∀ n : ℕ, N ≤ n → 0 < n)
    (hRank : ∀ n : ℕ, N ≤ n → |α+β+1| ≤ (n : ℝ))
    (hCut : ∀ n : ℕ, N ≤ n → szegoJacobiTrim β / (n : ℝ) ≤ Real.pi/2)
    (hAnchors : ∀ n : ℕ, N ≤ n → ∀ side : Bool,
      let θ := if side then Real.pi - szegoJacobiTrim β / (n : ℝ) else szegoJacobiTrim β / (n : ℝ)
      let e := (if side then β else α)+1/2
      |(P n).eval (Real.cos θ)| ≤ A*(n : ℝ)^e ∧
        |(P n).derivative.eval (Real.cos θ)| ≤ B*(n : ℝ)^(e+2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ θ ∈ Icc
      (szegoJacobiTrim β / (n : ℝ)) (Real.pi-szegoJacobiTrim β / (n : ℝ)),
      |szegoJacobiAngularValue α β (P n) θ| ≤ C := by
  obtain ⟨G, R, hG, hR, ha⟩ := exists_szegoJacobiAngularAnchor_bounds α β _
    (szegoJacobiTrim_pos β) hA hB
  refine ⟨G+3*R, by positivity, fun n hn θ hθ => ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h₀ n hn)
  have hl : szegoJacobiTrim β / (n : ℝ) ≤ Real.pi - szegoJacobiTrim β / (n : ℝ) :=
    by linarith only [hCut n hn]
  have h := ha n (P n) hpos (hCut n hn) (hAnchors n hn)
  exact szegoJacobiAngularValue_trimmed_bound n (P n) hα (h₀ n hn) (hRank n hn)
    (hP n hn) hG hR hl (h false).1 (h false).2 (h true).1 (h true).2 hθ

end ISDE
