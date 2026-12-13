module

public import UpperBoundsChromaticNumbers.Defs
public import Mathlib

public section

/-!
# Foundational Lattice & Voronoi Geometry Lemmas (Sections 2 and 5)

Core properties of full-rank lattices, Voronoi cells, covering radius, shortest vectors,
and proofs of Proposition 2.1, Lemma 2.2, Lemma 5.1, Proposition 5.2 (for sublattices of
width at least `1`, conditionally on an explicit Hermite inequality `hHermite`), and Lemma 5.3
(adapted: it assumes `v ∈ Λ`, which the printed lemma omits).
-/

namespace UpperBoundsChromaticNumbers

/-! ### Core Lattice & Voronoi Helpers -/

theorem isFullLattice_discrete {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) : DiscreteTopology Λ.toIntSubmodule := by
  rcases hΛ with ⟨b, hb⟩
  have h_eq : Λ.toIntSubmodule = Submodule.span ℤ (Set.range b) :=
    SetLike.coe_injective (by rw [AddSubgroup.coe_toIntSubmodule, hb])
  rw [h_eq]
  infer_instance

theorem isFullLattice_isZLattice {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) [DiscreteTopology Λ.toIntSubmodule] :
    IsZLattice ℝ Λ.toIntSubmodule := by
  refine ⟨?_⟩
  rcases hΛ with ⟨b, hb⟩
  rw [AddSubgroup.coe_toIntSubmodule, hb]
  exact ZSpan.span_top b

theorem isFullLattice_covolume_pos {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) : 0 < ZLattice.covolume Λ.toIntSubmodule := by
  have := isFullLattice_discrete hΛ
  have := isFullLattice_isZLattice hΛ
  exact ZLattice.covolume_pos Λ.toIntSubmodule

theorem isFullLattice_relIndex_pos {n : ℕ} {Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ) :
    0 < Γ.relIndex Λ := by
  have := isFullLattice_discrete hΛ
  have := isFullLattice_isZLattice hΛ
  have := isFullLattice_discrete hΓ
  have := isFullLattice_isZLattice hΓ
  have hsub : Γ.toIntSubmodule ≤ Λ.toIntSubmodule := fun x hx => hle hx
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' Γ.toIntSubmodule Λ.toIntSubmodule hsub
  rw [AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup] at hdiv
  have hpos : (0 : ℝ) < (Γ.relIndex Λ : ℝ) := by
    rw [← hdiv]
    exact div_pos (isFullLattice_covolume_pos hΓ) (isFullLattice_covolume_pos hΛ)
  exact Nat.cast_pos.mp hpos

theorem isFullLattice_covolume_sublattice {n : ℕ} {Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ) :
    ZLattice.covolume Γ.toIntSubmodule = (Γ.relIndex Λ : ℝ) * ZLattice.covolume Λ.toIntSubmodule := by
  have := isFullLattice_discrete hΛ
  have := isFullLattice_isZLattice hΛ
  have := isFullLattice_discrete hΓ
  have := isFullLattice_isZLattice hΓ
  have hsub : Γ.toIntSubmodule ≤ Λ.toIntSubmodule := fun x hx => hle hx
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' Γ.toIntSubmodule Λ.toIntSubmodule hsub
  rw [AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup] at hdiv
  exact (div_eq_iff (ne_of_gt (isFullLattice_covolume_pos hΛ))).mp hdiv

theorem voronoiCell_zero_mem {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ voronoiCell Λ := by
  intro b _
  simp

theorem voronoiCell_neg_mem {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ voronoiCell Λ) : -x ∈ voronoiCell Λ := by
  intro b hb
  rw [norm_neg, show -x - b = -(x - -b) by abel, norm_neg]
  exact hx (-b) (Λ.neg_mem hb)

theorem voronoiCell_mem_iff_inner {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ voronoiCell Λ ↔ ∀ b ∈ Λ, 2 * inner ℝ x b ≤ ‖b‖ ^ 2 := by
  refine forall₂_congr fun b _ => ?_
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - b)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem voronoiCell_convex {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (voronoiCell Λ) := by
  intro x hx y hy a b ha hb hab
  rw [voronoiCell_mem_iff_inner] at hx hy ⊢
  intro v hv
  have hinner : inner ℝ (a • x + b • y) v = a * inner ℝ x v + b * inner ℝ y v := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hinner]
  have h1 : a * (2 * inner ℝ x v) ≤ a * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (hx v hv) ha
  have h2 : b * (2 * inner ℝ y v) ≤ b * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (hy v hv) hb
  have h3 : (a + b) * ‖v‖ ^ 2 = ‖v‖ ^ 2 := by rw [hab, one_mul]
  linarith

theorem voronoiCell_isClosed {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) :
    IsClosed (voronoiCell Λ) := by
  have h_eq : voronoiCell Λ = ⋂ b ∈ (Λ : Set (EuclideanSpace ℝ (Fin n))), {x | ‖x‖ ≤ ‖x - b‖} := by
    ext x
    simp [voronoiCell]
  rw [h_eq]
  refine isClosed_biInter fun b _ => ?_
  exact isClosed_le continuous_norm (continuous_norm.comp (continuous_id.sub continuous_const))

theorem voronoiCell_isCompact {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) : IsCompact (voronoiCell Λ) := by
  refine Metric.isCompact_of_isClosed_isBounded (voronoiCell_isClosed Λ) ?_
  rcases hΛ with ⟨b, hb⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ i, ‖b i‖, fun x hx => ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := ZSpan.floor b x
  have hv : v ∈ Λ := by
    rw [← SetLike.mem_coe, hb]
    exact (ZSpan.floor b x).2
  calc ‖x‖ ≤ ‖x - v‖ := hx v hv
    _ = ‖ZSpan.fract b x‖ := by rw [ZSpan.fract_apply]
    _ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b x

theorem exists_nearest_lattice_point {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ Λ, x - v ∈ voronoiCell Λ := by
  rcases hΛ with ⟨b, hb⟩
  have hS_fin : (Metric.closedBall x ‖x‖ ∩ (Λ : Set (EuclideanSpace ℝ (Fin n)))).Finite := by
    rw [hb]
    exact ZSpan.setFinite_inter b Metric.isBounded_closedBall
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ hS_fin.toFinset :=
    hS_fin.mem_toFinset.mpr ⟨by simp [dist_zero_left], Λ.zero_mem⟩
  obtain ⟨v, hv_mem, hv_min⟩ := hS_fin.toFinset.exists_min_image (fun v => ‖x - v‖) ⟨0, h0_mem⟩
  have hv_ball : v ∈ Metric.closedBall x ‖x‖ := (hS_fin.mem_toFinset.mp hv_mem).1
  have hvΛ : v ∈ Λ := (hS_fin.mem_toFinset.mp hv_mem).2
  refine ⟨v, hvΛ, fun u hu => ?_⟩
  rw [sub_sub]
  by_cases hball : v + u ∈ Metric.closedBall x ‖x‖
  · exact hv_min (v + u) (hS_fin.mem_toFinset.mpr ⟨hball, Λ.add_mem hvΛ hu⟩)
  · have h1 : ‖x - v‖ ≤ ‖x‖ := by simpa [dist_eq_norm, norm_sub_rev] using hv_ball
    have h2 : ‖x‖ < ‖x - (v + u)‖ := by
      have : ¬ dist (v + u) x ≤ ‖x‖ := hball
      simpa [dist_eq_norm, norm_sub_rev] using not_le.mp this
    exact le_trans h1 h2.le

private lemma voronoiCell_norms_bddAbove {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) : BddAbove ((fun x => ‖x‖) '' voronoiCell Λ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (voronoiCell_isCompact hΛ).isBounded
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩

private lemma exists_minNorm_aux {n : ℕ} (hn : 0 < n)
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΛ : IsFullLattice n Λ) :
    ∃ w ∈ Λ, w ≠ 0 ∧ ∀ v ∈ Λ, v ≠ 0 → ‖w‖ ≤ ‖v‖ := by
  rcases hΛ with ⟨b, hb⟩
  let w0 : EuclideanSpace ℝ (Fin n) := b ⟨0, hn⟩
  have hw0Λ : w0 ∈ Λ := by
    rw [← SetLike.mem_coe, hb]
    exact Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
  have hw0_ne : w0 ≠ 0 := b.ne_zero ⟨0, hn⟩
  have hS_fin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖w0‖ ∩
      (Λ : Set (EuclideanSpace ℝ (Fin n)))).Finite := by
    rw [hb]
    exact ZSpan.setFinite_inter b Metric.isBounded_closedBall
  let T := hS_fin.toFinset.erase 0
  have hw0_mem : w0 ∈ T :=
    Finset.mem_erase.mpr ⟨hw0_ne, hS_fin.mem_toFinset.mpr ⟨by simp, hw0Λ⟩⟩
  obtain ⟨w, hwT, hw_min⟩ := T.exists_min_image (fun v => ‖v‖) ⟨w0, hw0_mem⟩
  have hw_ne : w ≠ 0 := (Finset.mem_erase.mp hwT).1
  have hwΛ : w ∈ Λ := (hS_fin.mem_toFinset.mp (Finset.mem_erase.mp hwT).2).2
  refine ⟨w, hwΛ, hw_ne, fun v hvΛ hv_ne => ?_⟩
  by_cases hv_le : ‖v‖ ≤ ‖w0‖
  · exact hw_min v (Finset.mem_erase.mpr ⟨hv_ne, hS_fin.mem_toFinset.mpr ⟨by simpa, hvΛ⟩⟩)
  · exact le_trans (hw_min w0 hw0_mem) (le_of_not_ge hv_le)

theorem coveringRadius_nonneg {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) : 0 ≤ coveringRadius Λ := by
  exact le_csSup (voronoiCell_norms_bddAbove hΛ) ⟨0, voronoiCell_zero_mem Λ, norm_zero⟩

theorem coveringRadius_pos {n : ℕ} (hn : 0 < n) {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) : 0 < coveringRadius Λ := by
  obtain ⟨w, _, hw_ne, hw_min⟩ := exists_minNorm_aux hn hΛ
  let x : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • w
  have hx_vor : x ∈ voronoiCell Λ := by
    intro b hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · have h2x : 2 * ‖x‖ = ‖w‖ := by
        simp [x, norm_smul]
      have hwb : ‖w‖ ≤ ‖b‖ := hw_min b hb hb0
      have htri : ‖b‖ ≤ ‖x - b‖ + ‖x‖ := by
        calc ‖b‖ = ‖-(x - b) + x‖ := by congr 1; abel
          _ ≤ ‖-(x - b)‖ + ‖x‖ := norm_add_le _ _
          _ = ‖x - b‖ + ‖x‖ := by rw [norm_neg]
      linarith
  have hx_pos : 0 < ‖x‖ := by
    have : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    simp [x, norm_smul, this]
  exact lt_of_lt_of_le hx_pos (le_csSup (voronoiCell_norms_bddAbove hΛ) ⟨x, hx_vor, rfl⟩)

theorem norm_le_coveringRadius {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ voronoiCell Λ) :
    ‖x‖ ≤ coveringRadius Λ := by
  exact le_csSup (voronoiCell_norms_bddAbove hΛ) ⟨x, hx, rfl⟩

theorem coveringRadius_le_of_forall {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ voronoiCell Λ, ‖x‖ ≤ R) : coveringRadius Λ ≤ R := by
  have _ := hΛ
  have _ := hR
  exact csSup_le ⟨0, 0, voronoiCell_zero_mem Λ, norm_zero⟩ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem diam_voronoiCell_eq_two_mul_coveringRadius {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΛ : IsFullLattice n Λ) :
    Metric.diam (voronoiCell Λ) = 2 * coveringRadius Λ := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by linarith [coveringRadius_nonneg hΛ]) fun x hx y hy => ?_
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ coveringRadius Λ + coveringRadius Λ :=
        add_le_add (norm_le_coveringRadius hΛ hx) (norm_le_coveringRadius hΛ hy)
      _ = 2 * coveringRadius Λ := by ring
  · have h_half : coveringRadius Λ ≤ Metric.diam (voronoiCell Λ) / 2 := by
      refine coveringRadius_le_of_forall hΛ (div_nonneg Metric.diam_nonneg (by norm_num)) fun x hx => ?_
      have hdist : dist x (-x) ≤ Metric.diam (voronoiCell Λ) :=
        Metric.dist_le_diam_of_mem (voronoiCell_isCompact hΛ).isBounded hx (voronoiCell_neg_mem hx)
      have h2x : dist x (-x) = 2 * ‖x‖ := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
        norm_num
      linarith
    linarith

theorem diam_voronoiCell_pos {n : ℕ} (hn : 0 < n)
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΛ : IsFullLattice n Λ) :
    0 < Metric.diam (voronoiCell Λ) := by
  rw [diam_voronoiCell_eq_two_mul_coveringRadius hΛ]
  exact mul_pos two_pos (coveringRadius_pos hn hΛ)

theorem exists_minNorm {n : ℕ} (hn : 0 < n)
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΛ : IsFullLattice n Λ) :
    ∃ w ∈ Λ, w ≠ 0 ∧ ‖w‖ = minNorm Λ := by
  obtain ⟨w, hwΛ, hw_ne, hw_min⟩ := exists_minNorm_aux hn hΛ
  refine ⟨w, hwΛ, hw_ne, le_antisymm ?_ ?_⟩
  · exact le_csInf ⟨‖w‖, w, hwΛ, hw_ne, rfl⟩ (by rintro _ ⟨v, hvΛ, hv_ne, rfl⟩; exact hw_min v hvΛ hv_ne)
  · exact csInf_le ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact norm_nonneg v⟩ ⟨w, hwΛ, hw_ne, rfl⟩

theorem minNorm_pos {n : ℕ} (hn : 0 < n)
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΛ : IsFullLattice n Λ) :
    0 < minNorm Λ := by
  obtain ⟨w, _, hw_ne, hwn⟩ := exists_minNorm hn hΛ
  rw [← hwn]
  exact norm_pos_iff.mpr hw_ne

theorem minNorm_le_norm {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Λ) (hv0 : v ≠ 0) :
    minNorm Λ ≤ ‖v‖ := by
  have _ := hΛ
  exact csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact norm_nonneg w⟩ ⟨v, hv, hv0, rfl⟩

theorem cellDist_nonneg {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ cellDist Λ v := by
  exact le_csInf ⟨dist 0 (v + 0), 0, voronoiCell_zero_mem Λ, 0, voronoiCell_zero_mem Λ, rfl⟩
    (by rintro _ ⟨x, _, y, _, rfl⟩; exact dist_nonneg)

theorem cellDist_neg {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : cellDist Λ (-v) = cellDist Λ v := by
  simp only [cellDist]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rw [dist_eq_norm, dist_eq_norm, show x - (-v + y) = -(y - (v + x)) by abel, norm_neg]
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rw [dist_eq_norm, dist_eq_norm, show x - (v + y) = -(y - (-v + x)) by abel, norm_neg]

theorem cellDist_le_dist {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ voronoiCell Λ) (hy : y ∈ voronoiCell Λ) :
    cellDist Λ v ≤ dist x (v + y) := by
  exact csInf_le ⟨0, by rintro _ ⟨a, _, b, _, rfl⟩; exact dist_nonneg⟩ ⟨x, hx, y, hy, rfl⟩

theorem sublatticeDist_le_cellDist {n : ℕ} {Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Γ) (hv0 : v ≠ 0) :
    sublatticeDist Λ Γ ≤ cellDist Λ v := by
  exact csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact cellDist_nonneg Λ w⟩ ⟨v, hv, hv0, rfl⟩

theorem le_sublatticeDist_of_forall {n : ℕ} (hn : 0 < n)
    {Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΓ : IsFullLattice n Γ)
    {D : ℝ} (h : ∀ v ∈ Γ, v ≠ 0 → D ≤ cellDist Λ v) :
    D ≤ sublatticeDist Λ Γ := by
  obtain ⟨w, hwΓ, hw0, _⟩ := exists_minNorm hn hΓ
  exact le_csInf ⟨cellDist Λ w, w, hwΓ, hw0, rfl⟩ (by rintro _ ⟨v, hvΓ, hv0, rfl⟩; exact h v hvΓ hv0)

theorem norm_sub_diam_le_cellDist {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ - Metric.diam (voronoiCell Λ) ≤ cellDist Λ v := by
  refine le_csInf ⟨dist 0 (v + 0), 0, voronoiCell_zero_mem Λ, 0, voronoiCell_zero_mem Λ, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hdiam : dist x y ≤ Metric.diam (voronoiCell Λ) :=
    Metric.dist_le_diam_of_mem (voronoiCell_isCompact hΛ).isBounded hx hy
  have htri : ‖v‖ ≤ dist x (v + y) + dist x y := by
    calc ‖v‖ = ‖-(x - (v + y)) + (x - y)‖ := by congr 1; abel
      _ ≤ ‖-(x - (v + y))‖ + ‖x - y‖ := norm_add_le _ _
      _ = dist x (v + y) + dist x y := by rw [norm_neg, ← dist_eq_norm, ← dist_eq_norm]
  linarith

/-! ### Challenge Theorem Proofs (Sections 2 & 5) -/

theorem lem_midpoint_proof {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    cellDist Λ v = 2 * Metric.infDist ((1 / 2 : ℝ) • v) (voronoiCell Λ) := by
  refine le_antisymm ?_ ?_
  · have h_half : cellDist Λ v / 2 ≤ Metric.infDist ((1 / 2 : ℝ) • v) (voronoiCell Λ) := by
      refine (Metric.le_infDist ⟨0, voronoiCell_zero_mem Λ⟩).mpr fun z hz => ?_
      have hcd : cellDist Λ v ≤ dist z (v + -z) :=
        cellDist_le_dist Λ v hz (voronoiCell_neg_mem hz)
      have hdist : dist z (v + -z) = 2 * dist ((1 / 2 : ℝ) • v) z := by
        rw [dist_eq_norm, dist_comm, dist_eq_norm,
          show z - (v + -z) = (2 : ℝ) • (z - (1 / 2 : ℝ) • v) by module, norm_smul]
        norm_num
      linarith
    linarith
  · refine le_csInf ⟨dist 0 (v + 0), 0, voronoiCell_zero_mem Λ, 0, voronoiCell_zero_mem Λ, rfl⟩ ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-y)
    have hm : m ∈ voronoiCell Λ :=
      voronoiCell_convex Λ hx (voronoiCell_neg_mem hy) (by norm_num) (by norm_num) (by norm_num)
    have hinf : Metric.infDist ((1 / 2 : ℝ) • v) (voronoiCell Λ) ≤ dist ((1 / 2 : ℝ) • v) m :=
      Metric.infDist_le_dist_of_mem hm
    have hdist : 2 * dist ((1 / 2 : ℝ) • v) m = dist x (v + y) := by
      rw [dist_eq_norm, dist_comm, dist_eq_norm,
        show (v + y) - x = (2 : ℝ) • ((1 / 2 : ℝ) • v - m) by dsimp [m]; module, norm_smul]
      norm_num
    linarith

theorem prop_width_criterion_proof {n : ℕ} (hn : 0 < n)
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ)
    (hd : 1 < coloringWidth Λ Γ) :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < coloringWidth Λ Γ → ChromaticIntervalLe n (Γ.relIndex Λ) ℓ) ∧
      ChromaticLe n (Γ.relIndex Λ) := by
  have hmain : ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < coloringWidth Λ Γ →
      ChromaticIntervalLe n (Γ.relIndex Λ) ℓ := by
    intro ℓ h1ℓ hℓd
    have hdiam_pos : 0 < Metric.diam (voronoiCell Λ) := diam_voronoiCell_pos hn hΛ
    have hℓ_pos : 0 < ℓ := lt_of_lt_of_le zero_lt_one h1ℓ
    have h_diam_lt : Metric.diam (voronoiCell Λ) < sublatticeDist Λ Γ / ℓ := by
      rw [lt_div_iff₀ hℓ_pos, mul_comm]
      exact (lt_div_iff₀ hdiam_pos).mp hℓd
    let t : ℝ := (Metric.diam (voronoiCell Λ) + sublatticeDist Λ Γ / ℓ) / 2
    have hdiam_lt_t : Metric.diam (voronoiCell Λ) < t := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_trans hdiam_pos hdiam_lt_t
    have ht_mul_lt : t * ℓ < sublatticeDist Λ Γ := by
      have ht_lt : t < sublatticeDist Λ Γ / ℓ := by dsimp [t]; linarith
      exact (lt_div_iff₀ hℓ_pos).mp ht_lt
    have hk_pos : 0 < Γ.relIndex Λ := isFullLattice_relIndex_pos hΛ hΓ hle
    have : Finite (Λ ⧸ Γ.addSubgroupOf Λ) := Nat.finite_of_card_ne_zero hk_pos.ne'
    let e : (Λ ⧸ Γ.addSubgroupOf Λ) ≃ Fin (Γ.relIndex Λ) := Finite.equivFinOfCardEq rfl
    let c : EuclideanSpace ℝ (Fin n) → Fin (Γ.relIndex Λ) := fun x =>
      let v := Classical.choose (exists_nearest_lattice_point hΛ (t • x))
      have hv : v ∈ Λ := (Classical.choose_spec (exists_nearest_lattice_point hΛ (t • x))).1
      e (QuotientAddGroup.mk ⟨v, hv⟩)
    refine ⟨c, fun x y hxyl hxyu hc => ?_⟩
    set vx := Classical.choose (exists_nearest_lattice_point hΛ (t • x))
    have hvx : vx ∈ Λ := (Classical.choose_spec (exists_nearest_lattice_point hΛ (t • x))).1
    have hvx_vor : t • x - vx ∈ voronoiCell Λ :=
      (Classical.choose_spec (exists_nearest_lattice_point hΛ (t • x))).2
    set vy := Classical.choose (exists_nearest_lattice_point hΛ (t • y))
    have hvy : vy ∈ Λ := (Classical.choose_spec (exists_nearest_lattice_point hΛ (t • y))).1
    have hvy_vor : t • y - vy ∈ voronoiCell Λ :=
      (Classical.choose_spec (exists_nearest_lattice_point hΛ (t • y))).2
    have hq : QuotientAddGroup.mk (s := Γ.addSubgroupOf Λ) ⟨vx, hvx⟩ =
        QuotientAddGroup.mk (s := Γ.addSubgroupOf Λ) ⟨vy, hvy⟩ :=
      e.injective hc
    rw [QuotientAddGroup.eq] at hq
    have hd_mem : vx - vy ∈ Γ := by
      have hneg : -vx + vy ∈ Γ := by
        simpa [AddSubgroup.mem_addSubgroupOf] using hq
      have heq : vx - vy = -(-vx + vy) := by abel
      rw [heq]
      exact Γ.neg_mem hneg
    by_cases hvxy : vx - vy = 0
    · have hveq : vx = vy := sub_eq_zero.mp hvxy
      have hdist_le : t * dist x y ≤ Metric.diam (voronoiCell Λ) := by
        have h1 : t * dist x y = dist (t • x - vx) (t • y - vy) := by
          rw [dist_eq_norm, dist_eq_norm, hveq,
            show (t • x - vy) - (t • y - vy) = t • (x - y) by module,
            norm_smul, Real.norm_of_nonneg ht_pos.le]
        rw [h1]
        exact Metric.dist_le_diam_of_mem (voronoiCell_isCompact hΛ).isBounded hvx_vor hvy_vor
      have h1_le : t ≤ t * dist x y := by
        simpa using mul_le_mul_of_nonneg_left hxyl ht_pos.le
      linarith
    · have hsub_le : sublatticeDist Λ Γ ≤ cellDist Λ (vx - vy) :=
        sublatticeDist_le_cellDist hd_mem hvxy
      have hcell_le : cellDist Λ (vx - vy) ≤ t * dist x y := by
        have h1 : dist (t • y - vy) ((vx - vy) + (t • x - vx)) = t * dist x y := by
          rw [dist_eq_norm, dist_eq_norm,
            show (t • y - vy) - ((vx - vy) + (t • x - vx)) = -(t • (x - y)) by module,
            norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        rw [← h1]
        exact cellDist_le_dist Λ (vx - vy) hvy_vor hvx_vor
      have h_le : t * dist x y ≤ t * ℓ := mul_le_mul_of_nonneg_left hxyu ht_pos.le
      linarith
  refine ⟨hmain, ?_⟩
  obtain ⟨c, hc⟩ := hmain 1 le_rfl hd
  exact ⟨c, fun x y hxy => hc x y hxy.ge hxy.le⟩

theorem lem_inradius_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (hΛ : IsFullLattice n Λ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : minNorm Λ ≤ ‖v‖) :
    cellDist Λ v ≤ ‖v‖ - minNorm Λ := by
  have hmin_pos : 0 < minNorm Λ := minNorm_pos hn hΛ
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hmin_pos hv
  let r : ℝ := minNorm Λ / 2
  let x : EuclideanSpace ℝ (Fin n) := (r / ‖v‖) • v
  have hx_norm : ‖x‖ = r := by
    have hcoeff : 0 ≤ r / ‖v‖ := by positivity
    rw [norm_smul, Real.norm_of_nonneg hcoeff, div_mul_cancel₀ _ hv_pos.ne']
  have hx_vor : x ∈ voronoiCell Λ := by
    intro b hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hmb : minNorm Λ ≤ ‖b‖ := minNorm_le_norm hΛ hb hb0
      have htri : ‖b‖ ≤ ‖x - b‖ + ‖x‖ := by
        calc ‖b‖ = ‖-(x - b) + x‖ := by congr 1; abel
          _ ≤ ‖-(x - b)‖ + ‖x‖ := norm_add_le _ _
          _ = ‖x - b‖ + ‖x‖ := by rw [norm_neg]
      have hr : 2 * ‖x‖ = minNorm Λ := by rw [hx_norm]; ring
      linarith
  have hcd : cellDist Λ v ≤ dist x (v + -x) := cellDist_le_dist Λ v hx_vor (voronoiCell_neg_mem hx_vor)
  have hdist : dist x (v + -x) = ‖v‖ - minNorm Λ := by
    have h1 : x - (v + -x) = -((1 - minNorm Λ / ‖v‖) • v) := by
      dsimp [x, r]
      module
    have hcoeff : 0 ≤ 1 - minNorm Λ / ‖v‖ := by
      rw [sub_nonneg, div_le_one hv_pos]
      exact hv
    rw [dist_eq_norm, h1, norm_neg, norm_smul, Real.norm_of_nonneg hcoeff, sub_mul, one_mul,
      div_mul_cancel₀ _ hv_pos.ne']
  linarith

theorem prop_shell_floor_proof {n : ℕ} (hn : 0 < n)
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ)
    (γ sStar : ℝ) (hγ : 0 < γ) (hs : 0 < sStar)
    (hHermite : minNorm Γ ^ n ≤ Real.sqrt (γ ^ n) * ZLattice.covolume Γ.toIntSubmodule)
    (hShell : ∀ v ∈ Λ, v ≠ 0 → ‖v‖ ^ 2 < sStar → cellDist Λ v < Metric.diam (voronoiCell Λ))
    (hProp : 1 ≤ coloringWidth Λ Γ) :
    Real.sqrt (sStar ^ n) / (Real.sqrt (γ ^ n) * ZLattice.covolume Λ.toIntSubmodule) ≤
      (Γ.relIndex Λ : ℝ) := by
  have hdiam_pos : 0 < Metric.diam (voronoiCell Λ) := diam_voronoiCell_pos hn hΛ
  have hdiam_le : Metric.diam (voronoiCell Λ) ≤ sublatticeDist Λ Γ := by
    simpa [one_mul] using (le_div_iff₀ hdiam_pos).mp hProp
  obtain ⟨w, hwΓ, hw0, hwn⟩ := exists_minNorm hn hΓ
  have hcell : Metric.diam (voronoiCell Λ) ≤ cellDist Λ w :=
    le_trans hdiam_le (sublatticeDist_le_cellDist hwΓ hw0)
  have hsq : sStar ≤ ‖w‖ ^ 2 := by
    by_contra hlt
    exact not_lt_of_ge hcell (hShell w (hle hwΓ) hw0 (lt_of_not_ge hlt))
  have hmin_sq : sStar ≤ minNorm Γ ^ 2 := by rwa [← hwn]
  have hs_pow : Real.sqrt (sStar ^ n) ≤ minNorm Γ ^ n := by
    refine Real.sqrt_le_iff.mpr ⟨pow_nonneg (minNorm_pos hn hΓ).le n, ?_⟩
    rw [← pow_mul, mul_comm n 2, pow_mul]
    exact pow_le_pow_left₀ hs.le hmin_sq n
  have hcov : ZLattice.covolume Γ.toIntSubmodule =
      (Γ.relIndex Λ : ℝ) * ZLattice.covolume Λ.toIntSubmodule :=
    isFullLattice_covolume_sublattice hΛ hΓ hle
  have hden_pos : 0 < Real.sqrt (γ ^ n) * ZLattice.covolume Λ.toIntSubmodule :=
    mul_pos (Real.sqrt_pos.mpr (pow_pos hγ n)) (isFullLattice_covolume_pos hΛ)
  refine (div_le_iff₀ hden_pos).mpr ?_
  exact le_trans hs_pow (hHermite.trans_eq (by rw [hcov]; ring))

theorem lem_radial_witness_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (hΛ : IsFullLattice n Λ)
    (e : ℕ) (he : 0 < e)
    (hInt : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, inner ℝ x y = (k : ℝ) / (e : ℝ))
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Λ) (N : ℝ) (hN : ‖v‖ ^ 2 = N)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hShell : ∀ u ∈ Λ, u ≠ 0 → ‖u‖ ^ 2 < 4 * s ^ 2 * N →
      s * ((⌊(e : ℝ) * Real.sqrt (N * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) / (e : ℝ) ≤ ‖u‖ ^ 2 / 2) :
    s • v ∈ voronoiCell Λ ∧ cellDist Λ v ≤ (1 - 2 * s) * Real.sqrt N := by
  have _ := hn
  have _ := hΛ
  have hs_vor : s • v ∈ voronoiCell Λ := by
    rw [voronoiCell_mem_iff_inner]
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    · by_cases hbig : 4 * s ^ 2 * N ≤ ‖u‖ ^ 2
      · have hsq : (2 * s * ‖v‖) ^ 2 ≤ ‖u‖ ^ 2 := by
          calc (2 * s * ‖v‖) ^ 2 = 4 * s ^ 2 * ‖v‖ ^ 2 := by ring
            _ = 4 * s ^ 2 * N := by rw [hN]
            _ ≤ ‖u‖ ^ 2 := hbig
        have hlin : 2 * s * ‖v‖ ≤ ‖u‖ := by
          nlinarith [norm_nonneg u, norm_nonneg v, hs0]
        have hcs : inner ℝ v u ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
        have h1 : 2 * inner ℝ (s • v) u ≤ (2 * s * ‖v‖) * ‖u‖ := by
          rw [real_inner_smul_left]
          have : 0 ≤ 2 * s := by linarith
          nlinarith
        have h2 : (2 * s * ‖v‖) * ‖u‖ ≤ ‖u‖ ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlin (norm_nonneg u)
        exact le_trans h1 h2
      · have hlt : ‖u‖ ^ 2 < 4 * s ^ 2 * N := lt_of_not_ge hbig
        obtain ⟨k, hk⟩ := hInt v hv u hu
        have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
        have hk_le : (k : ℝ) ≤ (e : ℝ) * Real.sqrt (N * ‖u‖ ^ 2) := by
          have hk_eq : (k : ℝ) = (e : ℝ) * inner ℝ v u := by
            rw [hk]
            field_simp [he_pos.ne']
          have hsqrt : Real.sqrt (N * ‖u‖ ^ 2) = ‖v‖ * ‖u‖ := by
            rw [← hN, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg v) (norm_nonneg u))]
          rw [hk_eq, hsqrt]
          exact mul_le_mul_of_nonneg_left (real_inner_le_norm v u) he_pos.le
        have hfloor : (k : ℝ) ≤ ((⌊(e : ℝ) * Real.sqrt (N * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) :=
          Int.cast_le.mpr (Int.le_floor.mpr hk_le)
        have hshell_u := hShell u hu hu0 hlt
        have hinner : inner ℝ (s • v) u ≤ ‖u‖ ^ 2 / 2 := by
          rw [real_inner_smul_left, hk]
          calc s * ((k : ℝ) / (e : ℝ))
              = s * (k : ℝ) / (e : ℝ) := by ring
            _ ≤ s * ((⌊(e : ℝ) * Real.sqrt (N * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) / (e : ℝ) := by
                gcongr
            _ ≤ ‖u‖ ^ 2 / 2 := hshell_u
        linarith
  refine ⟨hs_vor, ?_⟩
  have hcd : cellDist Λ v ≤ dist (s • v) (v + -(s • v)) :=
    cellDist_le_dist Λ v hs_vor (voronoiCell_neg_mem hs_vor)
  have hdist : dist (s • v) (v + -(s • v)) = (1 - 2 * s) * Real.sqrt N := by
    have h1 : s • v - (v + -(s • v)) = -((1 - 2 * s) • v) := by module
    have hcoeff : 0 ≤ 1 - 2 * s := by linarith
    have hsqrt : ‖v‖ = Real.sqrt N := by
      rw [← hN, Real.sqrt_sq (norm_nonneg v)]
    rw [dist_eq_norm, h1, norm_neg, norm_smul, Real.norm_of_nonneg hcoeff, hsqrt]
  linarith

end UpperBoundsChromaticNumbers
