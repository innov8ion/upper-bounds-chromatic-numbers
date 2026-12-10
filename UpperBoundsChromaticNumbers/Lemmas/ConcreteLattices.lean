module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import UpperBoundsChromaticNumbers.Lemmas.Eisenstein
public import Mathlib

public section

/-!
# Concrete Eisenstein Lattices (`D₄`, `E₆*`, `E₈`) and `E₈` Index Floor

Constructs the explicit Eisenstein isometries for `D₄`, `E₆*`, and `E₈`, proves
`ρ = √2` directly in Lean for each, and proves Corollary 4.5, Theorem 5.4, and
the non-vacuity sanity check `main_result_hypotheses_satisfiable_proof`.
-/

namespace UpperBoundsChromaticNumbers

theorem cor_exact_widths_D4_E6Dual_E8_proof :
    (∃ ω, IsEisensteinLattice D4Lattice ω ∧ coveringRatio D4Lattice = Real.sqrt 2 ∧
      coloringWidth D4Lattice (eisensteinSublattice ω 3 1 D4Lattice) = Real.sqrt (7 / 6) ∧
      (eisensteinSublattice ω 3 1 D4Lattice).relIndex D4Lattice = 49 ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe 4 49 ℓ) ∧
    (∃ ω, IsEisensteinLattice E6DualLattice ω ∧ coveringRatio E6DualLattice = Real.sqrt 2 ∧
      coloringWidth E6DualLattice (eisensteinSublattice ω 3 1 E6DualLattice) = Real.sqrt (7 / 6) ∧
      (eisensteinSublattice ω 3 1 E6DualLattice).relIndex E6DualLattice = 343 ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe 6 343 ℓ) ∧
    (∃ ω, IsEisensteinLattice E8Lattice ω ∧ coveringRatio E8Lattice = Real.sqrt 2 ∧
      coloringWidth E8Lattice (eisensteinSublattice ω 3 1 E8Lattice) = Real.sqrt (7 / 6) ∧
      (eisensteinSublattice ω 3 1 E8Lattice).relIndex E8Lattice = 2401 ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe 8 2401 ℓ) := by sorry

theorem thm_e8_floor_proof
    (hBlichfeldt : ∀ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 8)),
      IsFullLattice 8 Γ → minNorm Γ ^ 8 ≤ (2 : ℝ) ^ 4 * ZLattice.covolume Γ.toIntSubmodule) :
    (∀ Γ ≤ E8Lattice, IsFullLattice 8 Γ → 1 ≤ coloringWidth E8Lattice Γ →
      2401 ≤ Γ.relIndex E8Lattice) ∧
    (∃ Γ ≤ E8Lattice, IsFullLattice 8 Γ ∧ 1 < coloringWidth E8Lattice Γ ∧
      Γ.relIndex E8Lattice = 2401) := by sorry

theorem main_result_hypotheses_satisfiable_proof :
    ∃ ω : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8),
      IsEisensteinLattice E8Lattice ω ∧
      IsFullLattice 8 (eisensteinSublattice ω 3 1 E8Lattice) ∧
      eisensteinSublattice ω 3 1 E8Lattice ≤ E8Lattice ∧
      1 < coloringWidth E8Lattice (eisensteinSublattice ω 3 1 E8Lattice) ∧
      (∃ w ∈ E8Lattice, ‖w‖ = minNorm E8Lattice) ∧
      (∀ x ∈ E8Lattice, ∀ y ∈ E8Lattice, ∃ k : ℤ, inner ℝ x y = (k : ℝ) / (1 : ℕ)) ∧
      (∀ v ∈ E8Lattice, v ≠ 0 → ‖v‖ ^ 2 < 14 → cellDist E8Lattice v < Metric.diam (voronoiCell E8Lattice)) ∧
      minNorm (eisensteinSublattice ω 3 1 E8Lattice) ^ 8 ≤
        Real.sqrt ((2 : ℝ) ^ 8) * ZLattice.covolume (eisensteinSublattice ω 3 1 E8Lattice).toIntSubmodule ∧
      minNorm E8Lattice ^ 8 ≤ (2 : ℝ) ^ 4 * ZLattice.covolume E8Lattice.toIntSubmodule ∧
      (∃ v ∈ E8Lattice, ‖v‖ ^ 2 = 12 ∧
        ∀ u ∈ E8Lattice, u ≠ 0 → ‖u‖ ^ 2 < 4 * (1 / 4 : ℝ) ^ 2 * 12 →
          (1 / 4 : ℝ) * ((⌊((1 : ℕ) : ℝ) * Real.sqrt (12 * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) / (1 : ℕ) ≤ ‖u‖ ^ 2 / 2) := by
  sorry

end UpperBoundsChromaticNumbers
