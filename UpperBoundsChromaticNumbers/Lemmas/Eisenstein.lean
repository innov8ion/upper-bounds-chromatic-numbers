module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import Mathlib

public section

/-!
# Eisenstein Lattices and the Eisenstein Identity (Section 4)

For the hexagonal cell `hexCell`, proves its defining inequalities and the bound
`|z|² ≤ 1/3` on it (private lemmas), and the value of `hexDist` at `(3 + ω)/2`, `(5 + 2ω)/2`
and `m/2` for `m ≥ 2`; it does not prove that the cell is a regular hexagon. Proves
Proposition 4.1, Proposition 4.3 (directly, without the general Lemma 4.2), the index formula
`[Λ : αΛ] = |α|ⁿ` for `α ≠ 0`, and Theorem 4.4.
-/

namespace UpperBoundsChromaticNumbers

/-! ### Hexagonal Cell & Eisenstein Helpers -/

private lemma eisensteinNorm_nonneg (a b : ℤ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  have h : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private lemma eisensteinNorm_pos_of_ne (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 - a * b + b ^ 2 := by
  have h : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  rcases hab with ha | hb
  · by_cases hb : b = 0
    · subst hb
      have : 0 < a ^ 2 := sq_pos_iff.mpr ha
      nlinarith
    · have : 0 < b ^ 2 := sq_pos_iff.mpr hb
      nlinarith [sq_nonneg (2 * a - b)]
  · have : 0 < b ^ 2 := sq_pos_iff.mpr hb
    nlinarith [sq_nonneg (2 * a - b)]

private lemma eisensteinNorm_cases (a b : ℤ) :
    (a = 0 ∧ b = 0) ∨
    ((a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
      (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1)) ∨
    3 ≤ a ^ 2 - a * b + b ^ 2 := by
  by_cases h3 : 3 ≤ a ^ 2 - a * b + b ^ 2
  · exact Or.inr (Or.inr h3)
  · have hle : a ^ 2 - a * b + b ^ 2 ≤ 2 := by omega
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 ≤ 8 := by linarith
    have hb_sq : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * a - b)]
    have hb_bd : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    have ha_bd : -2 ≤ a ∧ a ≤ 2 := by
      have h1 : (2 * a - b) ^ 2 ≤ 8 := by nlinarith [sq_nonneg b]
      constructor <;> nlinarith [hb_bd.1, hb_bd.2]
    rcases hb_bd with ⟨hb1, hb2⟩
    rcases ha_bd with ⟨ha1, ha2⟩
    interval_cases b <;> interval_cases a <;> omega

private lemma omegaC_re : omegaC.re = -(1 / 2 : ℝ) := rfl

private lemma omegaC_im : omegaC.im = Real.sqrt 3 / 2 := rfl

private lemma complex_int_re (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * omegaC).re = (a : ℝ) - (b : ℝ) / 2 := by
  simp [omegaC_re]
  ring

private lemma complex_int_im (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * omegaC).im = Real.sqrt 3 / 2 * (b : ℝ) := by
  simp [omegaC_im]
  ring

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]

private lemma complex_int_normSq (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * omegaC‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  rw [complex_norm_sq_eq, complex_int_re, complex_int_im]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith

private lemma hexCell_mem_iff (z : ℂ) :
    z ∈ hexCell ↔ |z.re| ≤ 1 / 2 ∧ |z.re| + Real.sqrt 3 * |z.im| ≤ 1 := by
  have hsq_iff : ∀ a b : ℤ,
      (‖z‖ ≤ ‖z - ((a : ℂ) + (b : ℂ) * omegaC)‖) ↔
        2 * (z.re * ((a : ℂ) + (b : ℂ) * omegaC).re +
          z.im * ((a : ℂ) + (b : ℂ) * omegaC).im) ≤ ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    intro a b
    set u : ℂ := (a : ℂ) + (b : ℂ) * omegaC
    have hu_sq : u.re ^ 2 + u.im ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
      rw [← complex_norm_sq_eq, complex_int_normSq]
    rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg (z - u)),
      complex_norm_sq_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
    constructor <;> intro h <;> linarith [hu_sq]
  constructor
  · intro hz
    have h10 := (hsq_iff 1 0).mp (hz 1 0)
    have hn10 := (hsq_iff (-1) 0).mp (hz (-1) 0)
    have h01 := (hsq_iff 0 1).mp (hz 0 1)
    have h0n1 := (hsq_iff 0 (-1)).mp (hz 0 (-1))
    have h11 := (hsq_iff 1 1).mp (hz 1 1)
    have hn11 := (hsq_iff (-1) (-1)).mp (hz (-1) (-1))
    rw [complex_int_re, complex_int_im] at h10 hn10 h01 h0n1 h11 hn11
    norm_num at h10 hn10 h01 h0n1 h11 hn11
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
    · rw [abs_of_nonneg hre, abs_of_nonneg him]; linarith
    · rw [abs_of_nonneg hre, abs_of_nonpos him]; linarith
    · rw [abs_of_nonpos hre, abs_of_nonneg him]; linarith
    · rw [abs_of_nonpos hre, abs_of_nonpos him]; linarith
  · rintro ⟨h1, h2⟩ a b
    rw [hsq_iff]
    have him : Real.sqrt 3 * |z.im| ≤ 1 - |z.re| := by linarith
    have him_sq : 3 * z.im ^ 2 ≤ (1 - |z.re|) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) him 2
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_abs z.im]
    have h3z : 3 * (z.re ^ 2 + z.im ^ 2) ≤ 1 := by
      have hre0 : 0 ≤ |z.re| := abs_nonneg z.re
      have : 4 * |z.re| ^ 2 - 2 * |z.re| ≤ 0 := by nlinarith
      nlinarith [sq_abs z.re]
    rcases eisensteinNorm_cases a b with ⟨rfl, rfl⟩ | hunit | h3
    · simp
    · rcases abs_le.mp h1 with ⟨h1l, h1r⟩
      have hs1 : z.re + Real.sqrt 3 * z.im ≤ 1 := by
        nlinarith [le_abs_self z.re, le_abs_self z.im, Real.sqrt_nonneg 3]
      have hs2 : z.re - Real.sqrt 3 * z.im ≤ 1 := by
        nlinarith [le_abs_self z.re, neg_le_abs z.im, Real.sqrt_nonneg 3]
      have hs3 : -z.re + Real.sqrt 3 * z.im ≤ 1 := by
        nlinarith [neg_le_abs z.re, le_abs_self z.im, Real.sqrt_nonneg 3]
      have hs4 : -z.re - Real.sqrt 3 * z.im ≤ 1 := by
        nlinarith [neg_le_abs z.re, neg_le_abs z.im, Real.sqrt_nonneg 3]
      rcases hunit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [omegaC_re, omegaC_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
          Complex.zero_re, Complex.zero_im, Int.cast_one, Int.cast_zero, Int.cast_neg]
         norm_num
         linarith)
    · set u : ℂ := (a : ℂ) + (b : ℂ) * omegaC
      set N : ℝ := ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)
      have hN3 : (3 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast h3
      have hu_sq : u.re ^ 2 + u.im ^ 2 = N := by
        rw [← complex_norm_sq_eq, complex_int_normSq]
      have hcs : (z.re * u.re + z.im * u.im) ^ 2 ≤ (z.re ^ 2 + z.im ^ 2) * N := by
        rw [← hu_sq]
        nlinarith [sq_nonneg (z.re * u.im - z.im * u.re)]
      have hsq_le : (2 * (z.re * u.re + z.im * u.im)) ^ 2 ≤ N ^ 2 := by
        nlinarith
      nlinarith

private lemma hexCell_nonempty : hexCell.Nonempty :=
  ⟨0, (hexCell_mem_iff 0).mpr (by norm_num)⟩

private lemma hexCell_norm_sq_le {z : ℂ} (hz : z ∈ hexCell) : ‖z‖ ^ 2 ≤ 1 / 3 := by
  obtain ⟨h1, h2⟩ := (hexCell_mem_iff z).mp hz
  have him : Real.sqrt 3 * |z.im| ≤ 1 - |z.re| := by linarith
  have him_sq : 3 * z.im ^ 2 ≤ (1 - |z.re|) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) him 2
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_abs z.im]
  have hre0 : 0 ≤ |z.re| := abs_nonneg z.re
  have h3z : 3 * (z.re ^ 2 + z.im ^ 2) ≤ 1 := by
    have : 4 * |z.re| ^ 2 - 2 * |z.re| ≤ 0 := by nlinarith
    nlinarith [sq_abs z.re]
  rw [complex_norm_sq_eq]
  linarith

private lemma hexDist_pos_of_normSq_gt_one (a b : ℤ) (h : 1 < a ^ 2 - a * b + b ^ 2) :
    0 < hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := by
  have h3 : 3 ≤ a ^ 2 - a * b + b ^ 2 := by
    rcases eisensteinNorm_cases a b with ⟨rfl, rfl⟩ | hunit | h3
    · omega
    · rcases hunit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        omega
    · exact h3
  set z : ℂ := ((a : ℂ) + (b : ℂ) * omegaC) / 2
  have hz_sq : 3 / 4 ≤ ‖z‖ ^ 2 := by
    have hnorm : ‖z‖ = ‖(a : ℂ) + (b : ℂ) * omegaC‖ / 2 := by
      simp [z]
    rw [hnorm, div_pow, complex_int_normSq]
    have h3r : (3 : ℝ) ≤ ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by exact_mod_cast h3
    linarith
  have hz_lb : Real.sqrt (3 / 4) ≤ ‖z‖ := by
    rw [Real.sqrt_le_left (norm_nonneg z)]
    exact hz_sq
  have hgap : 0 < Real.sqrt (3 / 4) - Real.sqrt (1 / 3) := by
    have : Real.sqrt (1 / 3) < Real.sqrt (3 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine lt_of_lt_of_le hgap ((Metric.le_infDist hexCell_nonempty).mpr fun w hw => ?_)
  have hw_ub : ‖w‖ ≤ Real.sqrt (1 / 3) := by
    rw [← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt (hexCell_norm_sq_le hw)
  have htri : ‖z‖ - ‖w‖ ≤ dist z w := by
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le z w]
  linarith

theorem hexDist_three_add_omegaC :
    hexDist (((3 : ℂ) + (1 : ℂ) * omegaC) / 2) = Real.sqrt (7 / 12) := by
  set z : ℂ := ((3 : ℂ) + (1 : ℂ) * omegaC) / 2
  let q : ℂ := ⟨1 / 2, 1 / (2 * Real.sqrt 3)⟩
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq_mem : q ∈ hexCell := by
    rw [hexCell_mem_iff]
    constructor
    · simp [q]
    · simp only [q]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : Real.sqrt 3 * (1 / (2 * Real.sqrt 3)) = 1 / 2 := by field_simp
      linarith
  have hz_re : z.re = 5 / 4 := by
    simp [z, omegaC_re]; norm_num
  have hz_im : z.im = Real.sqrt 3 / 4 := by
    simp [z, omegaC_im]; ring
  have hdist_q : dist z q = Real.sqrt (7 / 12) := by
    rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, hz_re, hz_im, q]
    field_simp
    nlinarith [hsq3]
  refine le_antisymm ?_ ((Metric.le_infDist hexCell_nonempty).mpr fun w hw => ?_)
  · rw [← hdist_q]
    exact Metric.infDist_le_dist_of_mem hq_mem
  · rw [← hdist_q, dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg (z - q)) (norm_nonneg (z - w)),
      complex_norm_sq_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im,
      Complex.sub_re, Complex.sub_im, hz_re, hz_im]
    obtain ⟨h1, h2⟩ := (hexCell_mem_iff w).mp hw
    have hw1 : w.re ≤ 1 / 2 := (abs_le.mp h1).2
    have hw2 : w.re + Real.sqrt 3 * w.im ≤ 1 := by
      nlinarith [le_abs_self w.re, le_abs_self w.im, Real.sqrt_nonneg 3]
    have hdiff_q : (5 / 4 - q.re) ^ 2 + (Real.sqrt 3 / 4 - q.im) ^ 2 = 7 / 12 := by
      simp only [q]
      field_simp
      nlinarith [hsq3]
    have hid : (5 / 4 - w.re) ^ 2 + (Real.sqrt 3 / 4 - w.im) ^ 2 - 7 / 12 =
        (1 / 2 - w.re) ^ 2 + (1 / (2 * Real.sqrt 3) - w.im) ^ 2 +
          (4 / 3) * (1 / 2 - w.re) + (1 / 6) * (1 - w.re - Real.sqrt 3 * w.im) := by
      field_simp
      nlinarith [hsq3]
    rw [hdiff_q]
    have hpos1 : 0 ≤ (4 / 3 : ℝ) * (1 / 2 - w.re) := mul_nonneg (by norm_num) (by linarith)
    have hpos2 : 0 ≤ (1 / 6 : ℝ) * (1 - w.re - Real.sqrt 3 * w.im) :=
      mul_nonneg (by norm_num) (by linarith)
    linarith [sq_nonneg (1 / 2 - w.re), sq_nonneg (1 / (2 * Real.sqrt 3) - w.im)]

theorem hexDist_five_add_two_omegaC :
    hexDist (((5 : ℂ) + (2 : ℂ) * omegaC) / 2) = Real.sqrt (31 / 12) := by
  set z : ℂ := ((5 : ℂ) + (2 : ℂ) * omegaC) / 2
  let q : ℂ := ⟨1 / 2, 1 / (2 * Real.sqrt 3)⟩
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq_mem : q ∈ hexCell := by
    rw [hexCell_mem_iff]
    constructor
    · simp [q]
    · simp only [q]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : Real.sqrt 3 * (1 / (2 * Real.sqrt 3)) = 1 / 2 := by field_simp
      linarith
  have hz_re : z.re = 2 := by
    simp [z, omegaC_re]; norm_num
  have hz_im : z.im = Real.sqrt 3 / 2 := by
    simp [z, omegaC_im]
  have hdist_q : dist z q = Real.sqrt (31 / 12) := by
    rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, hz_re, hz_im, q]
    field_simp
    nlinarith [hsq3]
  refine le_antisymm ?_ ((Metric.le_infDist hexCell_nonempty).mpr fun w hw => ?_)
  · rw [← hdist_q]
    exact Metric.infDist_le_dist_of_mem hq_mem
  · rw [← hdist_q, dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg (z - q)) (norm_nonneg (z - w)),
      complex_norm_sq_eq, complex_norm_sq_eq, Complex.sub_re, Complex.sub_im,
      Complex.sub_re, Complex.sub_im, hz_re, hz_im]
    obtain ⟨h1, h2⟩ := (hexCell_mem_iff w).mp hw
    have hw1 : w.re ≤ 1 / 2 := (abs_le.mp h1).2
    have hw2 : w.re + Real.sqrt 3 * w.im ≤ 1 := by
      nlinarith [le_abs_self w.re, le_abs_self w.im, Real.sqrt_nonneg 3]
    have hdiff_q : (2 - q.re) ^ 2 + (Real.sqrt 3 / 2 - q.im) ^ 2 = 31 / 12 := by
      simp only [q]
      field_simp
      nlinarith [hsq3]
    have hid : (2 - w.re) ^ 2 + (Real.sqrt 3 / 2 - w.im) ^ 2 - 31 / 12 =
        (1 / 2 - w.re) ^ 2 + (1 / (2 * Real.sqrt 3) - w.im) ^ 2 +
          (7 / 3) * (1 / 2 - w.re) + (2 / 3) * (1 - w.re - Real.sqrt 3 * w.im) := by
      field_simp
      nlinarith [hsq3]
    rw [hdiff_q]
    have hpos1 : 0 ≤ (7 / 3 : ℝ) * (1 / 2 - w.re) := mul_nonneg (by norm_num) (by linarith)
    have hpos2 : 0 ≤ (2 / 3 : ℝ) * (1 - w.re - Real.sqrt 3 * w.im) :=
      mul_nonneg (by norm_num) (by linarith)
    linarith [sq_nonneg (1 / 2 - w.re), sq_nonneg (1 / (2 * Real.sqrt 3) - w.im)]

theorem hexDist_int_div_two (m : ℤ) (hm : 2 ≤ m) :
    hexDist (((m : ℂ) + (0 : ℂ) * omegaC) / 2) = ((m : ℝ) - 1) / 2 := by
  set z : ℂ := ((m : ℂ) + (0 : ℂ) * omegaC) / 2
  let q : ℂ := ⟨1 / 2, 0⟩
  have hq_mem : q ∈ hexCell := by
    rw [hexCell_mem_iff]
    simp [q]
    norm_num
  have hz_re : z.re = (m : ℝ) / 2 := by simp [z]
  have hz_im : z.im = 0 := by simp [z]
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdist_q : dist z q = ((m : ℝ) - 1) / 2 := by
    rw [dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.sub_re, Complex.sub_im, hz_re, hz_im, q, sub_zero]
    have : (m : ℝ) / 2 - 1 / 2 = ((m : ℝ) - 1) / 2 := by ring
    rw [this, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
  refine le_antisymm ?_ ((Metric.le_infDist hexCell_nonempty).mpr fun w hw => ?_)
  · rw [← hdist_q]
    exact Metric.infDist_le_dist_of_mem hq_mem
  · obtain ⟨h1, _⟩ := (hexCell_mem_iff w).mp hw
    have hw1 : w.re ≤ 1 / 2 := (abs_le.mp h1).2
    have hre : ((m : ℝ) - 1) / 2 ≤ (z - w).re := by
      rw [Complex.sub_re, hz_re]
      linarith
    have habs : (z - w).re ≤ ‖z - w‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm (z - w))
    rw [dist_eq_norm]
    linarith

private lemma omega_inner_self {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (ω x) = -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have h1 : ω x + x = -ω (ω x) := eq_neg_of_add_eq_zero_right (by
    have := hω x; rw [add_assoc] at this; exact this)
  have hsq : ‖ω x + x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h1, norm_neg, ω.norm_map, ω.norm_map]
  rw [norm_add_sq_real, ω.norm_map, real_inner_comm] at hsq
  linarith

private lemma omega_cube_eq {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (x : EuclideanSpace ℝ (Fin n)) :
    ω (ω (ω x)) = x := by
  have h1 := hω x
  have h2 := hω (ω x)
  have h2' : ω (ω (ω x)) = -(ω (ω x) + ω x) := eq_neg_of_add_eq_zero_left (by
    rw [add_assoc] at h2; exact h2)
  have h1' : ω (ω x) + ω x = -x := eq_neg_of_add_eq_zero_left h1
  rw [h2', h1', neg_neg]

private lemma real_eisenstein_norm_sq {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (r s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖r • x + s • ω x‖ ^ 2 = (r ^ 2 - r * s + s ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, ω.norm_map,
    real_inner_smul_left, real_inner_smul_right, omega_inner_self ω hω x,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private lemma eisensteinMul_norm_sq {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (a b : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖eisensteinMul ω a b x‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) * ‖x‖ ^ 2 := by
  simp only [eisensteinMul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change ‖(a : ℝ) • x + (b : ℝ) • ω x‖ ^ 2 = _
  rw [real_eisenstein_norm_sq ω hω]
  push_cast
  ring

private lemma eisensteinMul_norm {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (a b : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖eisensteinMul ω a b x‖ = Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) * ‖x‖ := by
  have hN : (0 : ℝ) ≤ ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast eisensteinNorm_nonneg a b
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hN, eisensteinMul_norm_sq ω hω]

private lemma eisensteinMul_comp_inv {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (a b : ℤ) :
    eisensteinMul ω a b ∘ₗ eisensteinMul ω (a - b) (-b) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) • LinearMap.id ∧
    eisensteinMul ω (a - b) (-b) ∘ₗ eisensteinMul ω a b =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) • LinearMap.id := by
  have hω2 : ∀ x, ω (ω x) = -(ω x + x) := fun x => eq_neg_of_add_eq_zero_left (by
    have := hω x; rw [add_assoc] at this; exact this)
  have hω_app : ∀ y : EuclideanSpace ℝ (Fin n), ω.toLinearMap y = ω y := fun _ => rfl
  constructor <;> ext1 x <;>
    simp only [LinearMap.comp_apply, eisensteinMul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hω_app, map_add, map_smul, hω2] <;>
    push_cast <;> module

private noncomputable def eisensteinEquiv {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap := eisensteinMul ω a b
  invFun := ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)⁻¹ • eisensteinMul ω (a - b) (-b)
  left_inv x := by
    have hN : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) ≠ 0 := by
      have hpos := eisensteinNorm_pos_of_ne a b hab
      exact_mod_cast hpos.ne'
    have hcomp := congrArg (fun f => f x) (eisensteinMul_comp_inv ω hω a b).2
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
    change ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)⁻¹ •
      eisensteinMul ω (a - b) (-b) (eisensteinMul ω a b x) = x
    rw [hcomp, smul_smul, inv_mul_cancel₀ hN, one_smul]
  right_inv x := by
    have hN : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) ≠ 0 := by
      have hpos := eisensteinNorm_pos_of_ne a b hab
      exact_mod_cast hpos.ne'
    have hcomp := congrArg (fun f => f x) (eisensteinMul_comp_inv ω hω a b).1
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
    change eisensteinMul ω a b (((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)⁻¹ •
      eisensteinMul ω (a - b) (-b) x) = x
    rw [map_smul, hcomp, smul_smul, inv_mul_cancel₀ hN, one_smul]

private noncomputable def eisensteinUnitIsometry {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toLinearMap :=
        (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ))⁻¹ • eisensteinMul ω a b
      invFun :=
        (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) / ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)) •
          eisensteinMul ω (a - b) (-b)
      left_inv x := by
        have hNpos : (0 : ℝ) < ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
          exact_mod_cast eisensteinNorm_pos_of_ne a b hab
        have hr : Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) ≠ 0 := by positivity
        have hcomp := congrArg (fun f => f x) (eisensteinMul_comp_inv ω hω a b).2
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
        change (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) / ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)) •
            eisensteinMul ω (a - b) (-b)
              ((Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ))⁻¹ • eisensteinMul ω a b x) = x
        rw [map_smul, hcomp, smul_smul, smul_smul]
        have h1 : (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) /
            ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)) *
            (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ))⁻¹ *
            ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) = 1 := by
          field_simp [hNpos.ne']
        rw [h1, one_smul]
      right_inv x := by
        have hNpos : (0 : ℝ) < ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
          exact_mod_cast eisensteinNorm_pos_of_ne a b hab
        have hr : Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) ≠ 0 := by positivity
        have hcomp := congrArg (fun f => f x) (eisensteinMul_comp_inv ω hω a b).1
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
        change (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ))⁻¹ •
            eisensteinMul ω a b
              ((Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) /
                ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)) • eisensteinMul ω (a - b) (-b) x) = x
        rw [map_smul, hcomp, smul_smul, smul_smul]
        have h1 : (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ))⁻¹ *
            (Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) /
            ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)) *
            ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) = 1 := by
          field_simp [hNpos.ne']
        rw [h1, one_smul] }
  norm_map' x := by
    have hNpos : (0 : ℝ) < ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast eisensteinNorm_pos_of_ne a b hab
    have hrpos : 0 < Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := Real.sqrt_pos.mpr hNpos
    change ‖(Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ))⁻¹ • eisensteinMul ω a b x‖ = ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le),
      eisensteinMul_norm ω hω, ← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul]

private lemma even_of_eisenstein {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) : Even n := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ω.toLinearMap + (1 / 2 : ℝ) • LinearMap.id
  let J : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (2 / Real.sqrt 3) • A
  have hω2 : ∀ x, ω (ω x) = -(ω x + x) := fun x => eq_neg_of_add_eq_zero_left (by
    have := hω x; rw [add_assoc] at this; exact this)
  have hω_app : ∀ y : EuclideanSpace ℝ (Fin n), ω.toLinearMap y = ω y := fun _ => rfl
  have hAA : A ∘ₗ A = -(3 / 4 : ℝ) • LinearMap.id := by
    ext1 x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hω_app, map_add, map_smul, hω2, A]
    module
  have h43 : (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 4 / 3 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hJJ : J ∘ₗ J = (-1 : ℝ) • LinearMap.id := by
    ext1 x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, J, map_smul]
    rw [smul_smul, h43]
    have hA : A (A x) = -(3 / 4 : ℝ) • x := by
      simpa using congrArg (fun f => f x) hAA
    rw [hA, smul_smul]
    norm_num
  have hdet : LinearMap.det J ^ 2 = (-1 : ℝ) ^ n := by
    rw [sq, ← LinearMap.det_comp, hJJ, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin]
  have hnonneg : (0 : ℝ) ≤ (-1 : ℝ) ^ n := by
    rw [← hdet]
    exact sq_nonneg _
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  rw [Odd.neg_one_pow hne] at hnonneg
  norm_num at hnonneg

private lemma covolume_map_scaled_isometry {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hΛ : IsFullLattice n Λ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (r : ℝ) (hr : 0 < r) (hTU : T.toLinearMap = r • U.toLinearMap) :
    let Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)) := AddSubgroup.map T.toLinearMap.toAddMonoidHom Λ
    ZLattice.covolume Γ.toIntSubmodule = r ^ n * ZLattice.covolume Λ.toIntSubmodule := by
  intro Γ
  rcases hΛ with ⟨b, hb⟩
  let b' := b.map T
  have hΛ_eq : Λ.toIntSubmodule = Submodule.span ℤ (Set.range b) :=
    SetLike.coe_injective (by rw [AddSubgroup.coe_toIntSubmodule, hb])
  have hΓ_set : (Γ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ (Set.range b') : Set (EuclideanSpace ℝ (Fin n))) := by
    have hmap : Submodule.map (T.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (Set.range b)) =
        Submodule.span ℤ (Set.range b') := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    ext y
    change (∃ x ∈ Λ, T x = y) ↔ y ∈ Submodule.span ℤ (Set.range b')
    rw [← hmap, Submodule.mem_map]
    refine exists_congr fun x => and_congr ?_ Iff.rfl
    rw [← SetLike.mem_coe, hb, SetLike.mem_coe]
  have hΓ_eq : Γ.toIntSubmodule = Submodule.span ℤ (Set.range b') :=
    SetLike.coe_injective (by rw [AddSubgroup.coe_toIntSubmodule, hΓ_set])
  have hΓ_full : IsFullLattice n Γ := ⟨b', hΓ_set⟩
  have hΛ_full : IsFullLattice n Λ := ⟨b, hb⟩
  have _ := isFullLattice_discrete hΛ_full
  have _ := isFullLattice_isZLattice hΛ_full
  have _ := isFullLattice_discrete hΓ_full
  have _ := isFullLattice_isZLattice hΓ_full
  have hFD_Λ : MeasureTheory.IsAddFundamentalDomain Λ.toIntSubmodule (ZSpan.fundamentalDomain b)
      MeasureTheory.volume := by
    rw [hΛ_eq]
    exact ZSpan.isAddFundamentalDomain b MeasureTheory.volume
  have hFD_Γ : MeasureTheory.IsAddFundamentalDomain Γ.toIntSubmodule (ZSpan.fundamentalDomain b')
      MeasureTheory.volume := by
    rw [hΓ_eq]
    exact ZSpan.isAddFundamentalDomain b' MeasureTheory.volume
  have hF_img : T.toLinearMap '' ZSpan.fundamentalDomain b = ZSpan.fundamentalDomain b' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [ZSpan.mem_fundamentalDomain] at hx ⊢
      intro i
      change (b'.repr (T x)) i ∈ Set.Ico 0 1
      simpa [b'] using hx i
    · intro hy
      refine ⟨T.symm y, ?_, by simp⟩
      rw [ZSpan.mem_fundamentalDomain] at hy ⊢
      intro i
      have := hy i
      simpa [b'] using this
  have hdetU : |LinearMap.det U.toLinearMap| = 1 := by
    have hball : U.toLinearMap '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 =
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [Metric.mem_ball, dist_zero_right] using hx
      · intro hy
        refine ⟨U.symm y, ?_, by simp⟩
        simpa [Metric.mem_ball, dist_zero_right] using hy
    have hvol := MeasureTheory.Measure.addHaar_image_linearMap
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
      U.toLinearMap (Metric.ball 0 1)
    rw [hball] at hvol
    have hpos : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
      (Metric.measure_ball_pos MeasureTheory.volume 0 one_pos).ne'
    have hfin : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
      (MeasureTheory.measure_ball_lt_top).ne
    have h1 : (1 : ENNReal) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
        ENNReal.ofReal |LinearMap.det U.toLinearMap| *
          MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [one_mul]; exact hvol
    have h2 : (1 : ENNReal) = ENNReal.ofReal |LinearMap.det U.toLinearMap| :=
      (ENNReal.mul_left_inj hpos hfin).mp h1
    have h3 : (1 : ℝ) = |LinearMap.det U.toLinearMap| := by
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using congrArg ENNReal.toReal h2
    exact h3.symm
  have hdetT : |LinearMap.det T.toLinearMap| = r ^ n := by
    rw [hTU, LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, hdetU, mul_one,
      abs_pow, abs_of_pos hr]
  have hcovΛ := ZLattice.covolume_eq_measure_fundamentalDomain Λ.toIntSubmodule MeasureTheory.volume hFD_Λ
  have hcovΓ := ZLattice.covolume_eq_measure_fundamentalDomain Γ.toIntSubmodule MeasureTheory.volume hFD_Γ
  rw [hcovΛ, hcovΓ, MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
    ← hF_img, MeasureTheory.Measure.addHaar_image_linearMap, hdetT,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]

private noncomputable def eisensteinMap {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := (z.re + z.im / Real.sqrt 3) • w + (2 * z.im / Real.sqrt 3) • ω w
  map_add' z₁ z₂ := by simp only [Complex.add_re, Complex.add_im]; module
  map_smul' c z := by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]; module

private lemma eisensteinMap_int {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (a b : ℤ) :
    eisensteinMap ω w ((a : ℂ) + (b : ℂ) * omegaC) = eisensteinMul ω a b w := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  simp only [eisensteinMap, LinearMap.coe_mk, AddHom.coe_mk, complex_int_re, complex_int_im,
    eisensteinMul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have h1 : ((a : ℝ) - (b : ℝ) / 2) + (Real.sqrt 3 / 2 * (b : ℝ)) / Real.sqrt 3 = (a : ℝ) := by
    field_simp; ring
  have h2 : 2 * (Real.sqrt 3 / 2 * (b : ℝ)) / Real.sqrt 3 = (b : ℝ) := by
    field_simp
  rw [h1, h2]
  rfl

private lemma eisensteinMap_half_int {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (a b : ℤ) :
    eisensteinMap ω w (((a : ℂ) + (b : ℂ) * omegaC) / 2) =
      (1 / 2 : ℝ) • eisensteinMul ω a b w := by
  have hz : (((a : ℂ) + (b : ℂ) * omegaC) / 2) = (1 / 2 : ℝ) • ((a : ℂ) + (b : ℂ) * omegaC) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [hz, map_smul, eisensteinMap_int]

private lemma eisensteinMap_norm {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0)
    (w : EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    ‖eisensteinMap ω w z‖ = ‖w‖ * ‖z‖ := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg w) (norm_nonneg z)),
    mul_pow, complex_norm_sq_eq]
  simp only [eisensteinMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [real_eisenstein_norm_sq ω hω]
  have hcoeff : (z.re + z.im / Real.sqrt 3) ^ 2 -
      (z.re + z.im / Real.sqrt 3) * (2 * z.im / Real.sqrt 3) + (2 * z.im / Real.sqrt 3) ^ 2 =
      z.re ^ 2 + z.im ^ 2 := by
    field_simp
    nlinarith [hsq3]
  rw [hcoeff, mul_comm]

private lemma eisensteinMap_omegaC {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0)
    (w : EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    eisensteinMap ω w (omegaC * z) = ω (eisensteinMap ω w z) := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hω2 : ω (ω w) = -(ω w + w) := eq_neg_of_add_eq_zero_left (by
    have := hω w; rw [add_assoc] at this; exact this)
  simp only [eisensteinMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hω2,
    Complex.mul_re, Complex.mul_im, omegaC_re, omegaC_im]
  have h1 : (-(1 / 2) * z.re - Real.sqrt 3 / 2 * z.im) +
      (-(1 / 2) * z.im + Real.sqrt 3 / 2 * z.re) / Real.sqrt 3 = -(2 * z.im / Real.sqrt 3) := by
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have h2 : 2 * (-(1 / 2) * z.im + Real.sqrt 3 / 2 * z.re) / Real.sqrt 3 =
      (z.re + z.im / Real.sqrt 3) - (2 * z.im / Real.sqrt 3) := by
    field_simp
    ring_nf
  rw [h1, h2]
  module

private lemma eisensteinMap_mem_span {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    eisensteinMap ω w z ∈ Submodule.span ℝ ({w, ω w} : Set (EuclideanSpace ℝ (Fin n))) :=
  Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩

private lemma eisensteinMap_surj_span {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Submodule.span ℝ ({w, ω w} : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ z : ℂ, eisensteinMap ω w z = p := by
  rcases Submodule.mem_span_pair.mp hp with ⟨r, s, rfl⟩
  refine ⟨⟨r - s / 2, Real.sqrt 3 / 2 * s⟩, ?_⟩
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  simp only [eisensteinMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (r - s / 2) + (Real.sqrt 3 / 2 * s) / Real.sqrt 3 = r := by field_simp; ring
  have h2 : 2 * (Real.sqrt 3 / 2 * s) / Real.sqrt 3 = s := by field_simp
  rw [h1, h2]

theorem eisensteinSublattice_le {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hE : IsEisensteinLattice Λ ω) (a b : ℤ) :
    eisensteinSublattice ω a b Λ ≤ Λ := by
  rintro _ ⟨x, hx, rfl⟩
  change (a : ℝ) • x + (b : ℝ) • ω x ∈ Λ
  rw [Int.cast_smul_eq_zsmul ℝ a x, Int.cast_smul_eq_zsmul ℝ b (ω x)]
  exact Λ.add_mem (Λ.zsmul_mem hx a) (Λ.zsmul_mem (hE.2.2 x hx) b)

theorem eisensteinSublattice_isFullLattice {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hE : IsEisensteinLattice Λ ω) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsFullLattice n (eisensteinSublattice ω a b Λ) := by
  rcases hE.1 with ⟨bas, hbas⟩
  let T := eisensteinEquiv ω hE.2.1 a b hab
  let bas' := bas.map T
  refine ⟨bas', ?_⟩
  have hmap : Submodule.map (T.toLinearMap.restrictScalars ℤ)
      (Submodule.span ℤ (Set.range bas)) = Submodule.span ℤ (Set.range bas') := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  ext y
  change (∃ x ∈ Λ, eisensteinMul ω a b x = y) ↔ y ∈ Submodule.span ℤ (Set.range bas')
  rw [← hmap, Submodule.mem_map]
  refine exists_congr fun x => and_congr ?_ Iff.rfl
  rw [← SetLike.mem_coe, hbas, SetLike.mem_coe]

/-! ### Challenge Theorem Proofs (Section 4: Prop 4.1, Prop 4.3, Thm 4.4) -/

theorem prop_planar_lower_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) :
    (∀ w ∈ Λ, w ≠ 0 →
      (∀ x ∈ voronoiCell Λ, ∃ p ∈ Submodule.span ℝ ({w, ω w} : Set _),
        (∀ y ∈ Submodule.span ℝ ({w, ω w} : Set _), inner ℝ (x - p) y = 0) ∧
        ∀ a b : ℤ, ‖p‖ ≤ ‖p - eisensteinMul ω a b w‖) ∧
      ∀ a b : ℤ, ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ≤
        Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ)) ∧
    Real.sqrt (7 / 3) * minNorm Λ ≤ sublatticeDist Λ (eisensteinSublattice ω 3 1 Λ) := by
  have hfirst : ∀ w ∈ Λ, w ≠ 0 →
      (∀ x ∈ voronoiCell Λ, ∃ p ∈ Submodule.span ℝ ({w, ω w} : Set _),
        (∀ y ∈ Submodule.span ℝ ({w, ω w} : Set _), inner ℝ (x - p) y = 0) ∧
        ∀ a b : ℤ, ‖p‖ ≤ ‖p - eisensteinMul ω a b w‖) ∧
      ∀ a b : ℤ, ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ≤
        Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ) := by
    intro w hw hw0
    let P := Submodule.span ℝ ({w, ω w} : Set (EuclideanSpace ℝ (Fin n)))
    have hproj : ∀ x ∈ voronoiCell Λ, ∃ p ∈ P,
        (∀ y ∈ P, inner ℝ (x - p) y = 0) ∧
        ∀ a b : ℤ, ‖p‖ ≤ ‖p - eisensteinMul ω a b w‖ := by
      intro x hx
      let p : EuclideanSpace ℝ (Fin n) := (P.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n))
      have hpP : p ∈ P := SetLike.coe_mem (P.orthogonalProjectionOnto x)
      have horth : ∀ y ∈ P, inner ℝ (x - p) y = 0 := by
        intro y hy
        rw [real_inner_comm]
        have hsub : x - P.starProjection x ∈ Pᗮ := P.sub_starProjection_mem_orthogonal x
        exact (Submodule.mem_orthogonal P _).mp hsub y hy
      refine ⟨p, hpP, horth, fun a b => ?_⟩
      let u := eisensteinMul ω a b w
      have huP : u ∈ P := Submodule.mem_span_pair.mpr ⟨(a : ℝ), (b : ℝ), rfl⟩
      have huΛ : u ∈ Λ := eisensteinSublattice_le hE a b ⟨w, hw, rfl⟩
      have hx_u : ‖x‖ ^ 2 ≤ ‖x - u‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) (hx u huΛ) 2
      have hpy1 : ‖x‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by
        have h := norm_add_sq_real (x - p) p
        rw [sub_add_cancel, horth p hpP] at h
        linarith
      have hpy2 : ‖x - u‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - u‖ ^ 2 := by
        have h := norm_add_sq_real (x - p) (p - u)
        rw [sub_add_sub_cancel, horth (p - u) (P.sub_mem hpP huP)] at h
        linarith
      have hp_sq : ‖p‖ ^ 2 ≤ ‖p - u‖ ^ 2 := by linarith
      nlinarith [norm_nonneg p, norm_nonneg (p - u)]
    refine ⟨hproj, fun a b => ?_⟩
    refine (Metric.le_infDist ⟨0, voronoiCell_zero_mem Λ⟩).mpr fun x hx => ?_
    obtain ⟨p, hpP, horth, hvor_p⟩ := hproj x hx
    obtain ⟨zp, hzp⟩ := eisensteinMap_surj_span ω w hpP
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hzp_hex : zp ∈ hexCell := by
      intro c d
      have hcd := hvor_p c d
      rw [← hzp, ← eisensteinMap_int ω w c d, ← map_sub,
        eisensteinMap_norm ω hE.2.1, eisensteinMap_norm ω hE.2.1] at hcd
      exact le_of_mul_le_mul_left hcd hw_pos
    let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • eisensteinMul ω a b w
    have hmP : m ∈ P := by
      dsimp [m]
      rw [← eisensteinMap_half_int ω w a b]
      exact eisensteinMap_mem_span ω w _
    have hpy : ‖m - x‖ ^ 2 = ‖m - p‖ ^ 2 + ‖x - p‖ ^ 2 := by
      have h := norm_sub_sq_real (m - p) (x - p)
      rw [show (m - p) - (x - p) = m - x by abel, real_inner_comm,
        horth (m - p) (P.sub_mem hmP hpP)] at h
      linarith
    have hmp_le : ‖m - p‖ ≤ dist m x := by
      rw [dist_eq_norm]
      nlinarith [sq_nonneg ‖x - p‖, norm_nonneg (m - p), norm_nonneg (m - x)]
    have hmp_eq : ‖m - p‖ = ‖w‖ * dist (((a : ℂ) + (b : ℂ) * omegaC) / 2) zp := by
      dsimp [m]
      rw [← eisensteinMap_half_int ω w a b, ← hzp, ← map_sub, eisensteinMap_norm ω hE.2.1,
        dist_eq_norm]
    have hhex_le : hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ≤
        dist (((a : ℂ) + (b : ℂ) * omegaC) / 2) zp :=
      Metric.infDist_le_dist_of_mem hzp_hex
    calc ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2)
        ≤ ‖w‖ * dist (((a : ℂ) + (b : ℂ) * omegaC) / 2) zp :=
          mul_le_mul_of_nonneg_left hhex_le (norm_nonneg w)
      _ = ‖m - p‖ := hmp_eq.symm
      _ ≤ dist m x := hmp_le
  refine ⟨hfirst, ?_⟩
  have hΓ : IsFullLattice n (eisensteinSublattice ω 3 1 Λ) :=
    eisensteinSublattice_isFullLattice hE 3 1 (by decide)
  refine le_sublatticeDist_of_forall hn hΓ ?_
  rintro v ⟨w, hw, rfl⟩ hv0
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [eisensteinMul] at hv0
  have hmid := lem_midpoint_proof Λ (eisensteinMul ω 3 1 w)
  have hinf := (hfirst w hw hw0).2 3 1
  rw [show ((3 : ℤ) : ℂ) = 3 by norm_num, show ((1 : ℤ) : ℂ) = 1 by norm_num,
    hexDist_three_add_omegaC] at hinf
  have h2sqrt : 2 * Real.sqrt (7 / 12) = Real.sqrt (7 / 3) := by
    have h1 : (2 : ℝ) * Real.sqrt (7 / 12) = Real.sqrt (2 ^ 2 * (7 / 12)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h1]
    norm_num
  have hmin : minNorm Λ ≤ ‖w‖ := minNorm_le_norm hE.1 hw hw0
  calc Real.sqrt (7 / 3) * minNorm Λ
      ≤ Real.sqrt (7 / 3) * ‖w‖ := mul_le_mul_of_nonneg_left hmin (Real.sqrt_nonneg _)
    _ = 2 * (‖w‖ * Real.sqrt (7 / 12)) := by rw [← h2sqrt]; ring
    _ ≤ 2 * Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω 3 1 w) (voronoiCell Λ) := by linarith
    _ = cellDist Λ (eisensteinMul ω 3 1 w) := hmid.symm

private lemma voronoiCell_map_omega {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hE : IsEisensteinLattice Λ ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ voronoiCell Λ) :
    ω x ∈ voronoiCell Λ := by
  intro b hb
  have hb2 : ω (ω b) ∈ Λ := hE.2.2 (ω b) (hE.2.2 b hb)
  have h1 := hx (ω (ω b)) hb2
  have hmap : ω (x - ω (ω b)) = ω x - b := by
    rw [map_sub, omega_cube_eq ω hE.2.1]
  rw [← ω.norm_map x, ← ω.norm_map (x - ω (ω b)), hmap] at h1
  exact h1

private lemma voronoiCell_convex_le_one {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ voronoiCell Λ) (hy : y ∈ voronoiCell Λ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • x + b • y ∈ voronoiCell Λ := by
  rw [voronoiCell_mem_iff_inner] at hx hy ⊢
  intro v hv
  have hinner : inner ℝ (a • x + b • y) v = a * inner ℝ x v + b * inner ℝ y v := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hinner]
  have h1 : a * (2 * inner ℝ x v) ≤ a * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (hx v hv) ha
  have h2 : b * (2 * inner ℝ y v) ≤ b * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (hy v hv) hb
  have h3 : (a + b) * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hab
  linarith

theorem prop_eisenstein_upper_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) (w : EuclideanSpace ℝ (Fin n))
    (hw : w ∈ Λ) (hmin : ‖w‖ = minNorm Λ) :
    let q : EuclideanSpace ℝ (Fin n) := (1 / 3 : ℝ) • ((2 : ℝ) • w + ω w)
    (q ∈ voronoiCell Λ ∧ -q ∈ voronoiCell Λ ∧ ω q ∈ voronoiCell Λ ∧ -ω q ∈ voronoiCell Λ ∧
      ω (ω q) ∈ voronoiCell Λ ∧ -ω (ω q) ∈ voronoiCell Λ) ∧
    (∀ x ∈ Submodule.span ℝ ({w, ω w} : Set _),
      x ∈ voronoiCell Λ ↔ ∀ a b : ℤ, ‖x‖ ≤ ‖x - eisensteinMul ω a b w‖) ∧
    (∀ a b : ℤ, Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ) =
      ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2)) := by
  intro q
  have hmin_pos : 0 < minNorm Λ := minNorm_pos hn hE.1
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hmin]; exact hmin_pos.ne')
  have hq_mem : q ∈ voronoiCell Λ := by
    intro u hu
    have hq_norm_sq : ‖q‖ ^ 2 = (1 / 3 : ℝ) * ‖w‖ ^ 2 := by
      have hq' : q = (2 / 3 : ℝ) • w + (1 / 3 : ℝ) • ω w := by dsimp [q]; module
      rw [hq', real_eisenstein_norm_sq ω hE.2.1]
      ring
    have hid : ‖u‖ ^ 2 + ‖u - w‖ ^ 2 + ‖u - (w + ω w)‖ ^ 2 =
        3 * ‖u - q‖ ^ 2 + ‖w‖ ^ 2 := by
      have hww : ‖w + ω w‖ ^ 2 = ‖w‖ ^ 2 := by
        have h1 : w + ω w = -ω (ω w) := by
          rw [add_comm w (ω w)]
          exact eq_neg_of_add_eq_zero_right (by have := hE.2.1 w; rw [add_assoc] at this; exact this)
        rw [h1, norm_neg, ω.norm_map, ω.norm_map]
      have h3q : (3 : ℝ) • q = (2 : ℝ) • w + ω w := by dsimp [q]; module
      have hinner_q : 3 * inner ℝ u q = 2 * inner ℝ u w + inner ℝ u (ω w) := by
        rw [← real_inner_smul_right, h3q, inner_add_right, real_inner_smul_right]
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hww, hq_norm_sq,
        inner_add_right] at *
      linarith
    have hww0 : w + ω w ≠ 0 := by
      intro h0
      have h1 : w + ω w = -ω (ω w) := by
        rw [add_comm w (ω w)]
        exact eq_neg_of_add_eq_zero_right (by have := hE.2.1 w; rw [add_assoc] at this; exact this)
      rw [h0] at h1
      have : ‖ω (ω w)‖ = 0 := by rw [← norm_neg, ← h1, norm_zero]
      rw [ω.norm_map, ω.norm_map] at this
      exact hw0 (norm_eq_zero.mp this)
    have hww_ne_w : w + ω w ≠ w := by
      intro h0
      have h1 : ω w = 0 := add_eq_left.mp h0
      have : ‖ω w‖ = 0 := by rw [h1, norm_zero]
      rw [ω.norm_map] at this
      exact hw0 (norm_eq_zero.mp this)
    have hw_sq_le : ∀ v ∈ Λ, v ≠ 0 → ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v hv hv0 =>
      pow_le_pow_left₀ (norm_nonneg w) (by rw [hmin]; exact minNorm_le_norm hE.1 hv hv0) 2
    have hsum_ge : 2 * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖u - w‖ ^ 2 + ‖u - (w + ω w)‖ ^ 2 := by
      by_cases hu0 : u = 0
      · have h1 : u - w ≠ 0 := by subst hu0; simp [hw0]
        have h2 : u - (w + ω w) ≠ 0 := by subst hu0; rw [zero_sub, neg_ne_zero]; exact hww0
        have h1m := Λ.sub_mem hu hw
        have h2m := Λ.sub_mem hu (Λ.add_mem hw (hE.2.2 w hw))
        nlinarith [hw_sq_le _ h1m h1, hw_sq_le _ h2m h2, sq_nonneg ‖u‖]
      · by_cases huw : u = w
        · have h2 : u - (w + ω w) ≠ 0 := by subst huw; exact sub_ne_zero.mpr hww_ne_w.symm
          have h2m := Λ.sub_mem hu (Λ.add_mem hw (hE.2.2 w hw))
          nlinarith [hw_sq_le u hu hu0, hw_sq_le _ h2m h2, sq_nonneg ‖u - w‖]
        · have h1 : u - w ≠ 0 := sub_ne_zero.mpr huw
          have h1m := Λ.sub_mem hu hw
          nlinarith [hw_sq_le u hu hu0, hw_sq_le _ h1m h1, sq_nonneg ‖u - (w + ω w)‖]
    have hq_le : ‖q‖ ^ 2 ≤ ‖q - u‖ ^ 2 := by
      rw [norm_sub_rev]
      linarith
    exact le_of_sq_le_sq hq_le (norm_nonneg (q - u))
  have h6 : q ∈ voronoiCell Λ ∧ -q ∈ voronoiCell Λ ∧ ω q ∈ voronoiCell Λ ∧
      -ω q ∈ voronoiCell Λ ∧ ω (ω q) ∈ voronoiCell Λ ∧ -ω (ω q) ∈ voronoiCell Λ :=
    ⟨hq_mem, voronoiCell_neg_mem hq_mem, voronoiCell_map_omega hE hq_mem,
      voronoiCell_neg_mem (voronoiCell_map_omega hE hq_mem),
      voronoiCell_map_omega hE (voronoiCell_map_omega hE hq_mem),
      voronoiCell_neg_mem (voronoiCell_map_omega hE (voronoiCell_map_omega hE hq_mem))⟩
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let v0 : ℂ := ⟨1 / 2, 1 / (2 * Real.sqrt 3)⟩
  let v1 : ℂ := ⟨-(1 / 2), 1 / (2 * Real.sqrt 3)⟩
  let v2 : ℂ := ⟨0, -(1 / Real.sqrt 3)⟩
  let hm0 : ℂ := ⟨1 / 2, 0⟩
  have hv0_map : eisensteinMap ω w v0 = q := by
    simp only [eisensteinMap, LinearMap.coe_mk, AddHom.coe_mk, v0]
    have h1 : 1 / 2 + 1 / (2 * Real.sqrt 3) / Real.sqrt 3 = 2 / 3 := by
      field_simp; nlinarith [hsq3]
    have h2 : 2 * (1 / (2 * Real.sqrt 3)) / Real.sqrt 3 = 1 / 3 := by
      field_simp; nlinarith [hsq3]
    rw [h1, h2]
    dsimp [q]; module
  have hv1_eq : omegaC * v0 = v1 := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, omegaC_re, omegaC_im, v0, v1] <;>
      field_simp <;> nlinarith [hsq3]
  have hv2_eq : omegaC * v1 = v2 := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, omegaC_re, omegaC_im, v1, v2] <;>
      field_simp <;> nlinarith [hsq3]
  have hv1_map : eisensteinMap ω w v1 = ω q := by
    rw [← hv1_eq, eisensteinMap_omegaC ω hE.2.1, hv0_map]
  have hv2_map : eisensteinMap ω w v2 = ω (ω q) := by
    rw [← hv2_eq, eisensteinMap_omegaC ω hE.2.1, hv1_map]
  have hhm0_map : eisensteinMap ω w hm0 ∈ voronoiCell Λ := by
    have hcomb : hm0 = (1 / 2 : ℝ) • v0 + (1 / 2 : ℝ) • (-v1) := by
      apply Complex.ext <;> simp [hm0, v0, v1, Complex.real_smul]; ring
    rw [hcomb, map_add, map_smul, map_smul, map_neg, hv0_map, hv1_map]
    exact voronoiCell_convex Λ h6.1 h6.2.2.2.1 (by norm_num) (by norm_num) (by norm_num)
  have hhex_sub_vor : ∀ z ∈ hexCell, eisensteinMap ω w z ∈ voronoiCell Λ := by
    have hnonneg : ∀ z ∈ hexCell, 0 ≤ z.re → eisensteinMap ω w z ∈ voronoiCell Λ := by
      intro z hz hre
      obtain ⟨h1, h2⟩ := (hexCell_mem_iff z).mp hz
      rw [abs_of_nonneg hre] at h1 h2
      rcases le_total 0 z.im with him | him
      · rw [abs_of_nonneg him] at h2
        by_cases hsec : Real.sqrt 3 * z.im ≤ z.re
        · have hz_eq : z = (2 * z.re - 2 * Real.sqrt 3 * z.im) • hm0 +
              (2 * Real.sqrt 3 * z.im) • v0 := by
            apply Complex.ext <;> simp [hm0, v0, Complex.real_smul]
            · ring
            · field_simp
          rw [hz_eq, map_add, map_smul, map_smul, hv0_map]
          exact voronoiCell_convex_le_one Λ hhm0_map h6.1
            (by linarith) (by positivity) (by linarith)
        · have hz_eq : z = (2 * z.re) • v0 + (Real.sqrt 3 * z.im - z.re) • (-v2) := by
            apply Complex.ext <;> simp [v0, v2, Complex.real_smul]
            field_simp [hs3]
            ring_nf
            rw [mul_inv_cancel₀ hs3, one_mul]
          rw [hz_eq, map_add, map_smul, map_smul, map_neg, hv0_map, hv2_map]
          exact voronoiCell_convex_le_one Λ h6.1 h6.2.2.2.2.2
            (by linarith) (by linarith) (by linarith)
      · rw [abs_of_nonpos him] at h2
        by_cases hsec : Real.sqrt 3 * (-z.im) ≤ z.re
        · have hz_eq : z = (2 * z.re + 2 * Real.sqrt 3 * z.im) • hm0 +
              (-2 * Real.sqrt 3 * z.im) • (-v1) := by
            apply Complex.ext <;> simp [hm0, v1, Complex.real_smul]
            · ring
            · field_simp
          rw [hz_eq, map_add, map_smul, map_smul, map_neg, hv1_map]
          exact voronoiCell_convex_le_one Λ hhm0_map h6.2.2.2.1
            (by linarith) (by nlinarith [Real.sqrt_nonneg 3]) (by linarith)
        · have hz_eq : z = (2 * z.re) • (-v1) + (-Real.sqrt 3 * z.im - z.re) • v2 := by
            apply Complex.ext <;> simp [v1, v2, Complex.real_smul]
            field_simp [hs3]
            ring_nf
            rw [mul_inv_cancel₀ hs3, one_mul]
          rw [hz_eq, map_add, map_smul, map_smul, map_neg, hv1_map, hv2_map]
          exact voronoiCell_convex_le_one Λ h6.2.2.2.1 h6.2.2.2.2.1
            (by linarith) (by linarith) (by linarith)
    intro z hz
    rcases le_total 0 z.re with hre | hre
    · exact hnonneg z hz hre
    · have hneg_hex : -z ∈ hexCell := by
        rw [hexCell_mem_iff] at hz ⊢
        simpa using hz
      have hmem := hnonneg (-z) hneg_hex (by simp; linarith)
      rw [map_neg] at hmem
      simpa using voronoiCell_neg_mem hmem
  have hspan_iff : ∀ x ∈ Submodule.span ℝ ({w, ω w} : Set _),
      x ∈ voronoiCell Λ ↔ ∀ a b : ℤ, ‖x‖ ≤ ‖x - eisensteinMul ω a b w‖ := by
    intro x hxP
    constructor
    · intro hx a b
      exact hx _ (eisensteinSublattice_le hE a b ⟨w, hw, rfl⟩)
    · intro hx
      obtain ⟨z, rfl⟩ := eisensteinMap_surj_span ω w hxP
      have hz_hex : z ∈ hexCell := by
        intro a b
        have hab := hx a b
        rw [← eisensteinMap_int ω w a b, ← map_sub,
          eisensteinMap_norm ω hE.2.1, eisensteinMap_norm ω hE.2.1] at hab
        exact le_of_mul_le_mul_left hab (norm_pos_iff.mpr hw0)
      exact hhex_sub_vor z hz_hex
  refine ⟨h6, hspan_iff, fun a b => ?_⟩
  have hlower := (prop_planar_lower_proof hn Λ ω hE).1 w hw hw0
  refine le_antisymm ?_ (hlower.2 a b)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set z0 : ℂ := ((a : ℂ) + (b : ℂ) * omegaC) / 2
  have hdiv : Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ) / ‖w‖ ≤
      hexDist z0 := by
    refine (Metric.le_infDist hexCell_nonempty).mpr fun z hz => ?_
    have hz_vor : eisensteinMap ω w z ∈ voronoiCell Λ := hhex_sub_vor z hz
    have hinf_le : Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ) ≤
        dist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (eisensteinMap ω w z) :=
      Metric.infDist_le_dist_of_mem hz_vor
    have hdist_eq : dist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (eisensteinMap ω w z) =
        ‖w‖ * dist z0 z := by
      rw [← eisensteinMap_half_int ω w a b, dist_eq_norm, ← map_sub,
        eisensteinMap_norm ω hE.2.1, dist_eq_norm]
    rw [hdist_eq] at hinf_le
    exact (div_le_iff₀' hw_pos).mpr hinf_le
  exact (div_le_iff₀' hw_pos).mp hdiv

theorem thm_eisenstein_identity_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) :
    (∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      (eisensteinSublattice ω a b Λ).relIndex Λ = (a ^ 2 - a * b + b ^ 2).natAbs ^ (n / 2) ∧
      sublatticeDist Λ (eisensteinSublattice ω a b Λ) =
        2 * minNorm Λ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ∧
      (1 < a ^ 2 - a * b + b ^ 2 → ∀ w ∈ Λ, w ≠ 0 →
        (cellDist Λ (eisensteinMul ω a b w) = sublatticeDist Λ (eisensteinSublattice ω a b Λ) ↔
          ‖w‖ = minNorm Λ))) ∧
    sublatticeDist Λ (eisensteinSublattice ω 3 1 Λ) ^ 2 = (7 / 3 : ℝ) * minNorm Λ ^ 2 ∧
    coloringWidth Λ (eisensteinSublattice ω 3 1 Λ) = Real.sqrt (7 / 3) / coveringRatio Λ ∧
    (∀ m : ℤ, 2 ≤ m →
      sublatticeDist Λ (eisensteinSublattice ω m 0 Λ) = ((m : ℝ) - 1) * minNorm Λ) := by
  obtain ⟨w0, hw0Λ, hw0_ne, hw0_min⟩ := exists_minNorm hn hE.1
  have hpart1 : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      (eisensteinSublattice ω a b Λ).relIndex Λ = (a ^ 2 - a * b + b ^ 2).natAbs ^ (n / 2) ∧
      sublatticeDist Λ (eisensteinSublattice ω a b Λ) =
        2 * minNorm Λ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ∧
      (1 < a ^ 2 - a * b + b ^ 2 → ∀ w ∈ Λ, w ≠ 0 →
        (cellDist Λ (eisensteinMul ω a b w) = sublatticeDist Λ (eisensteinSublattice ω a b Λ) ↔
          ‖w‖ = minNorm Λ)) := by
    intro a b hab
    let Γ := eisensteinSublattice ω a b Λ
    have hΓ_full : IsFullLattice n Γ := eisensteinSublattice_isFullLattice hE a b hab
    have hΓ_le : Γ ≤ Λ := eisensteinSublattice_le hE a b
    have hidx : Γ.relIndex Λ = (a ^ 2 - a * b + b ^ 2).natAbs ^ (n / 2) := by
      have hNpos : 0 < a ^ 2 - a * b + b ^ 2 := eisensteinNorm_pos_of_ne a b hab
      have hN_real_pos : (0 : ℝ) < ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by exact_mod_cast hNpos
      let r := Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ)
      have hr : 0 < r := Real.sqrt_pos.mpr hN_real_pos
      let T := eisensteinEquiv ω hE.2.1 a b hab
      let U := eisensteinUnitIsometry ω hE.2.1 a b hab
      have hTU : T.toLinearMap = r • U.toLinearMap := by
        ext1 x
        change eisensteinMul ω a b x = r • (r⁻¹ • eisensteinMul ω a b x)
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hcov_map := covolume_map_scaled_isometry Λ hE.1 T U r hr hTU
      have hΓ_eq_map : Γ = AddSubgroup.map T.toLinearMap.toAddMonoidHom Λ := rfl
      rw [← hΓ_eq_map] at hcov_map
      have hcov_sub := isFullLattice_covolume_sublattice hE.1 hΓ_full hΓ_le
      have hcov_pos := isFullLattice_covolume_pos hE.1
      have hidx_real : (Γ.relIndex Λ : ℝ) = r ^ n := by
        have hmul : (Γ.relIndex Λ : ℝ) * ZLattice.covolume Λ.toIntSubmodule =
            r ^ n * ZLattice.covolume Λ.toIntSubmodule := by
          rw [← hcov_sub, hcov_map]
        exact mul_right_cancel₀ hcov_pos.ne' hmul
      have heven : Even n := even_of_eisenstein ω hE.2.1
      rcases heven with ⟨k, hk⟩
      have hk_div : n / 2 = k := by omega
      have hr_pow : r ^ n = (((a ^ 2 - a * b + b ^ 2).natAbs ^ (n / 2) : ℕ) : ℝ) := by
        have hnat : ((a ^ 2 - a * b + b ^ 2).natAbs : ℤ) = a ^ 2 - a * b + b ^ 2 :=
          Int.natAbs_of_nonneg hNpos.le
        have hnat_r : ((a ^ 2 - a * b + b ^ 2).natAbs : ℝ) =
            ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
          rw [← hnat]
          simp
        nth_rw 1 [show n = 2 * k by omega]
        rw [pow_mul, show r ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) from
          Real.sq_sqrt hN_real_pos.le, ← hnat_r, hk_div]
        push_cast
        rfl
      rw [hr_pow] at hidx_real
      exact Nat.cast_injective hidx_real
    have hsubdist : sublatticeDist Λ Γ =
        2 * minNorm Λ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := by
      refine le_antisymm ?_ ?_
      · let v0 := eisensteinMul ω a b w0
        have hv0Γ : v0 ∈ Γ := ⟨w0, hw0Λ, rfl⟩
        have hv0_ne : v0 ≠ 0 := by
          intro h0
          have hnorm0 : ‖v0‖ = 0 := by rw [h0, norm_zero]
          rw [eisensteinMul_norm ω hE.2.1] at hnorm0
          have hNpos : (0 : ℝ) < ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
            exact_mod_cast eisensteinNorm_pos_of_ne a b hab
          have hsr : Real.sqrt ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr hNpos).ne'
          rcases mul_eq_zero.mp hnorm0 with h | h
          · exact hsr h
          · exact hw0_ne (norm_eq_zero.mp h)
        have hup := (prop_eisenstein_upper_proof hn Λ ω hE w0 hw0Λ hw0_min).2.2 a b
        have hcd : cellDist Λ v0 = 2 * ‖w0‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := by
          rw [lem_midpoint_proof Λ v0, hup]
          ring
        calc sublatticeDist Λ Γ ≤ cellDist Λ v0 := sublatticeDist_le_cellDist hv0Γ hv0_ne
          _ = 2 * minNorm Λ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := by rw [hcd, hw0_min]
      · refine le_sublatticeDist_of_forall hn hΓ_full ?_
        rintro v ⟨w, hwΛ, rfl⟩ hv0
        have hw_ne : w ≠ 0 := by
          rintro rfl
          simp [eisensteinMul] at hv0
        have hlow := (prop_planar_lower_proof hn Λ ω hE).1 w hwΛ hw_ne
        have hinf := hlow.2 a b
        have hmin_le : minNorm Λ ≤ ‖w‖ := minNorm_le_norm hE.1 hwΛ hw_ne
        have hhex_nn : 0 ≤ hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := Metric.infDist_nonneg
        calc 2 * minNorm Λ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2)
            ≤ 2 * ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := by
              nlinarith [mul_le_mul_of_nonneg_right hmin_le hhex_nn]
          _ ≤ 2 * Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ) := by
              linarith
          _ = cellDist Λ (eisensteinMul ω a b w) := (lem_midpoint_proof Λ _).symm
    refine ⟨hidx, hsubdist, fun hgt1 w hwΛ hw_ne => ?_⟩
    rw [hsubdist]
    have hhex_pos : 0 < hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) :=
      hexDist_pos_of_normSq_gt_one a b hgt1
    constructor
    · intro hcell
      have hlow := (prop_planar_lower_proof hn Λ ω hE).1 w hwΛ hw_ne
      have hinf := hlow.2 a b
      have hle : 2 * ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ≤
          2 * minNorm Λ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := by
        rw [← hcell, lem_midpoint_proof Λ (eisensteinMul ω a b w)]
        linarith
      have h2h_pos : 0 < 2 * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) := by linarith
      have hw_le : ‖w‖ ≤ minNorm Λ :=
        le_of_mul_le_mul_right (by linarith) h2h_pos
      exact le_antisymm hw_le (minNorm_le_norm hE.1 hwΛ hw_ne)
    · intro hwn
      have hup := (prop_eisenstein_upper_proof hn Λ ω hE w hwΛ hwn).2.2 a b
      rw [lem_midpoint_proof Λ (eisensteinMul ω a b w), hup, hwn]
      ring
  have h31 : sublatticeDist Λ (eisensteinSublattice ω 3 1 Λ) =
      Real.sqrt (7 / 3) * minNorm Λ := by
    have h := (hpart1 3 1 (by decide)).2.1
    rw [show ((3 : ℤ) : ℂ) = 3 by norm_num, show ((1 : ℤ) : ℂ) = 1 by norm_num,
      hexDist_three_add_omegaC] at h
    have h2sqrt : 2 * Real.sqrt (7 / 12) = Real.sqrt (7 / 3) := by
      have h1 : (2 : ℝ) * Real.sqrt (7 / 12) = Real.sqrt (2 ^ 2 * (7 / 12)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h1]
      norm_num
    rw [h, ← h2sqrt]
    ring
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · rw [h31, mul_pow, Real.sq_sqrt (by norm_num)]
  · rw [coloringWidth, coveringRatio, h31, diam_voronoiCell_eq_two_mul_coveringRadius hE.1]
    have hcov_pos : 0 < coveringRadius Λ := coveringRadius_pos hn hE.1
    have hmin_pos : 0 < minNorm Λ := minNorm_pos hn hE.1
    field_simp
  · intro m hm
    have hm0 : m ≠ 0 := by omega
    have h := (hpart1 m 0 (Or.inl hm0)).2.1
    rw [show ((0 : ℤ) : ℂ) = 0 by norm_num, hexDist_int_div_two m hm] at h
    rw [h]
    ring

end UpperBoundsChromaticNumbers
