import Gap8.Coefficients
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Gap8

open MeasureTheory Set
open scoped Interval Topology

/-- The `Li₂` integrand, named once for analytic and certificate reuse. -/
noncomputable def li2Integrand (t : ℝ) : ℝ :=
  1 / (Real.log t) ^ 2

theorem li2_eq_integral_li2Integrand (x : ℝ) :
    li2 x = ∫ t in (2 : ℝ)..x, li2Integrand t := by
  rfl

theorem log_pos_of_two_le {t : ℝ} (ht : 2 ≤ t) : 0 < Real.log t :=
  Real.log_pos (by linarith)

theorem log_ne_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : Real.log t ≠ 0 :=
  (log_pos_of_two_le ht).ne'

theorem li2Integrand_pos {t : ℝ} (ht : 2 ≤ t) : 0 < li2Integrand t := by
  unfold li2Integrand
  exact one_div_pos.mpr (sq_pos_of_pos (log_pos_of_two_le ht))

theorem li2Integrand_nonneg {t : ℝ} (ht : 2 ≤ t) : 0 ≤ li2Integrand t :=
  (li2Integrand_pos ht).le

theorem li2Integrand_continuousAt {t : ℝ} (ht : 2 ≤ t) :
    ContinuousAt li2Integrand t := by
  unfold li2Integrand
  exact continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2)
    (pow_ne_zero _ (log_ne_zero_of_two_le ht))

theorem li2Integrand_continuousOn_Ici : ContinuousOn li2Integrand (Ici 2) := by
  intro t ht
  exact (li2Integrand_continuousAt ht).continuousWithinAt

theorem li2Integrand_intervalIntegrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable li2Integrand volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact li2Integrand_continuousOn_Ici.mono fun _ hx => ha.trans hx.1

theorem li2_two : li2 2 = 0 := by
  simp [li2]

theorem li2_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li2 x := by
  rw [li2_eq_integral_li2Integrand]
  exact intervalIntegral.integral_nonneg hx fun t ht => li2Integrand_nonneg ht.1

theorem li2_monotoneOn : MonotoneOn li2 (Ici 2) := by
  intro x hx y hy hxy
  have h2x : 2 ≤ x := hx
  have hxyInt := li2Integrand_intervalIntegrable h2x hxy
  have h2xInt := li2Integrand_intervalIntegrable le_rfl h2x
  have hadd := intervalIntegral.integral_add_adjacent_intervals h2xInt hxyInt
  rw [li2_eq_integral_li2Integrand, li2_eq_integral_li2Integrand]
  rw [← hadd]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hxy fun t ht =>
      li2Integrand_nonneg (h2x.trans ht.1))

/-- Exact first derivative on the domain where all denominators are nonzero. -/
theorem hasDerivAt_li2Integrand {t : ℝ} (ht : 1 < t) :
    HasDerivAt li2Integrand (-2 / (t * (Real.log t) ^ 3)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hlog2raw := (Real.hasDerivAt_log ht0).pow 2
  have hlog2 : HasDerivAt (fun x : ℝ => Real.log x ^ 2)
      (2 * Real.log t * t⁻¹) t := by
    apply (hlog2raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    norm_num
  have h := hlog2.inv (pow_ne_zero 2 hlog0)
  apply (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [li2Integrand])).congr_deriv
  field_simp [ht0, hlog0]

theorem deriv_li2Integrand {t : ℝ} (ht : 1 < t) :
    deriv li2Integrand t = -2 / (t * (Real.log t) ^ 3) :=
  (hasDerivAt_li2Integrand ht).deriv

/-- The first-derivative formula itself has the explicit second derivative. -/
theorem hasDerivAt_li2Integrand_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => -2 / (x * (Real.log x) ^ 3))
      (2 * (Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hlog3raw := (Real.hasDerivAt_log ht0).pow 3
  have hlog3 : HasDerivAt (fun x : ℝ => Real.log x ^ 3)
      (3 * Real.log t ^ 2 * t⁻¹) t := by
    apply (hlog3raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    norm_num
  have hden : HasDerivAt (fun x : ℝ => x * Real.log x ^ 3)
      (1 * Real.log t ^ 3 + t * (3 * Real.log t ^ 2 * t⁻¹)) t :=
    (hasDerivAt_id t).mul hlog3
  have hden0 : t * Real.log t ^ 3 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 3 hlog0)
  have h := (hasDerivAt_const t (-2 : ℝ)).div hden hden0
  have h' : HasDerivAt (fun x : ℝ => -2 / (x * Real.log x ^ 3))
      ((0 * (t * Real.log t ^ 3) - (-2) *
        (1 * Real.log t ^ 3 + t * (3 * Real.log t ^ 2 * t⁻¹))) /
          (t * Real.log t ^ 3) ^ 2) t :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  apply h'.congr_deriv
  field_simp [ht0, hlog0]
  ring

/-- Explicit second derivative identity for `li2Integrand`. -/
theorem li2Integrand_second_derivative {t : ℝ} (ht : 1 < t) :
    deriv (deriv li2Integrand) t =
      2 * (Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4) := by
  have hlocal : ∀ᶠ x in 𝓝 t,
      deriv li2Integrand x = -2 / (x * (Real.log x) ^ 3) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact deriv_li2Integrand hx
  rw [Filter.EventuallyEq.deriv_eq hlocal]
  exact (hasDerivAt_li2Integrand_deriv ht).deriv

theorem li2Integrand_second_derivative_pos {t : ℝ} (ht : 2 ≤ t) :
    0 < 2 * (Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4) := by
  have hlog := log_pos_of_two_le ht
  have htpos : 0 < t := by linarith
  positivity

theorem li2Integrand_second_derivative_nonneg {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ 2 * (Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4) :=
  (li2Integrand_second_derivative_pos ht).le

/-- Convexity on the full semantic domain used by every mesh cell. -/
theorem li2Integrand_convexOn : ConvexOn ℝ (Ici 2) li2Integrand := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici (𝕜 := ℝ) 2)
    li2Integrand_continuousOn_Ici
    (f' := fun t => -2 / (t * (Real.log t) ^ 3))
    (f'' := fun t => 2 * (Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4))
  · intro t ht
    rw [interior_Ici] at ht
    change 2 < t at ht
    exact (hasDerivAt_li2Integrand (by linarith)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    change 2 < t at ht
    exact (hasDerivAt_li2Integrand_deriv (by linarith)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    change 2 < t at ht
    exact li2Integrand_second_derivative_nonneg ht.le

private theorem setAverage_id_Icc {a b : ℝ} (hab : a < b) :
    (⨍ x in Icc a b, x ∂volume) = (a + b) / 2 := by
  rw [setAverage_eq, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab.le)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  simp only [integral_id, smul_eq_mul]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

private theorem setAverage_li2Integrand_Icc {a b : ℝ} (hab : a < b) :
    (⨍ x in Icc a b, li2Integrand x ∂volume) =
      (b - a)⁻¹ * ∫ x in a..b, li2Integrand x := by
  rw [setAverage_eq, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab.le)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  rfl

private theorem li2Integrand_cell_lower_of_lt {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    (b - a) * li2Integrand ((a + b) / 2) ≤
      ∫ t in a..b, li2Integrand t := by
  have hvol0 : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hjensen := li2Integrand_convexOn.map_set_average_le
    li2Integrand_continuousOn_Ici isClosed_Ici hvol0 isCompact_Icc.measure_lt_top.ne
    (f := id) (t := Icc a b)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact ha.trans hx.1)
    (continuousOn_id.integrableOn_Icc)
    (by simpa [Function.comp_def] using
      (li2Integrand_continuousOn_Ici.mono fun _ hx => ha.trans hx.1).integrableOn_Icc)
  simp only [id_eq] at hjensen
  rw [setAverage_id_Icc hab, setAverage_li2Integrand_Icc hab] at hjensen
  have hwidth : 0 < b - a := sub_pos.mpr hab
  exact (le_inv_mul_iff₀ hwidth).mp hjensen

private theorem li2Integrand_below_chord {a b x : ℝ} (ha : 2 ≤ a) (hab : a < b)
    (hx : x ∈ Icc a b) :
    li2Integrand x ≤
      ((b - x) * li2Integrand a + (x - a) * li2Integrand b) / (b - a) := by
  let u : ℝ := (b - x) / (b - a)
  let v : ℝ := (x - a) / (b - a)
  have hw : 0 < b - a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) hw.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hw.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp
    ring
  have hcomb := li2Integrand_convexOn.2 (show a ∈ Ici 2 from ha)
    (show b ∈ Ici 2 from ha.trans hab.le) hu hv huv
  have hxcomb : u * a + v * b = x := by
    dsimp [u, v]
    field_simp
    ring
  rw [smul_eq_mul, smul_eq_mul, hxcomb] at hcomb
  calc
    li2Integrand x ≤ u * li2Integrand a + v * li2Integrand b := hcomb
    _ = ((b - x) * li2Integrand a + (x - a) * li2Integrand b) / (b - a) := by
      dsimp [u, v]
      field_simp

private theorem chord_integral {a b fa fb : ℝ} (hab : a < b) :
    (∫ x in a..b, ((b - x) * fa + (x - a) * fb) / (b - a)) =
      (b - a) / 2 * (fa + fb) := by
  have hw : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hfun :
      (fun x : ℝ => ((b - x) * fa + (x - a) * fb) / (b - a)) =
        fun x => (b * fa - a * fb) / (b - a) + ((fb - fa) / (b - a)) * x := by
    funext x
    field_simp
    ring
  rw [hfun]
  have hc : IntervalIntegrable (fun _x : ℝ => (b * fa - a * fb) / (b - a))
      volume a b := (by fun_prop : Continuous fun _x : ℝ => (b * fa - a * fb) / (b - a)).continuousOn.intervalIntegrable
  have hx : IntervalIntegrable (fun x : ℝ => ((fb - fa) / (b - a)) * x)
      volume a b := (by fun_prop : Continuous fun x : ℝ => ((fb - fa) / (b - a)) * x).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_add hc hx]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem li2Integrand_cell_upper_of_lt {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    (∫ t in a..b, li2Integrand t) ≤
      (b - a) / 2 * (li2Integrand a + li2Integrand b) := by
  have hf := li2Integrand_intervalIntegrable ha hab.le
  have hg : IntervalIntegrable
      (fun x => ((b - x) * li2Integrand a + (x - a) * li2Integrand b) / (b - a))
      volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    (∫ t in a..b, li2Integrand t) ≤
        ∫ x in a..b,
          ((b - x) * li2Integrand a + (x - a) * li2Integrand b) / (b - a) :=
      intervalIntegral.integral_mono_on hab.le hf hg fun x hx =>
        li2Integrand_below_chord ha hab hx
    _ = (b - a) / 2 * (li2Integrand a + li2Integrand b) := chord_integral hab

/-- Reusable one-cell Hermite--Hadamard midpoint/trapezoid enclosure, including `a = b`. -/
theorem li2Integrand_oneCell_enclosure {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b - a) * li2Integrand ((a + b) / 2) ≤
        ∫ t in a..b, li2Integrand t ∧
      (∫ t in a..b, li2Integrand t) ≤
        (b - a) / 2 * (li2Integrand a + li2Integrand b) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  · exact ⟨li2Integrand_cell_lower_of_lt ha hab,
      li2Integrand_cell_upper_of_lt ha hab⟩

end Gap8
