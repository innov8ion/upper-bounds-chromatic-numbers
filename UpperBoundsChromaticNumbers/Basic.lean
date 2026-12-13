module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.ConcreteLattices
public import Mathlib

public section

/-!
# Supporting Proof Development & Non-Vacuity Sanity Checks

This module re-exports supporting lemmas and proves that the hypotheses of the
general and conditional theorems in `Challenge.lean` are simultaneously satisfiable,
except that the universal hypothesis `hBlichfeldt` of `thm_e8_floor` is only checked
at `E₈` and `(3 + ω) E₈` (it is Blichfeldt's theorem, which is not proved here).
-/

namespace UpperBoundsChromaticNumbers

/-- Non-vacuity sanity check: `E₈` is a full-rank Eisenstein lattice with a shortest vector `w`,
a full-rank sublattice `Γ = (3 + ω) E₈ ≤ E₈` with `1 < coloringWidth E₈ Γ`, integral
inner products (`e = 1`), shell floor hypotheses at `(γ = 2, s* = 14)` on `(E₈, Γ)`, and radial
witness vector `v ∈ E₈` with `‖v‖² = 12` at `s = 1/4`. This confirms simultaneous satisfiability
of the hypotheses of `prop_width_criterion`, `prop_planar_lower`, `prop_eisenstein_upper`,
`thm_eisenstein_identity`, `prop_product_rule` (at `s = 1`), `lem_inradius`, `prop_shell_floor`,
and `lem_radial_witness`. For `thm_e8_floor` it verifies the inner sublattice and width hypotheses
with `Γ = (3 + ω) E₈` (not with `Γ = E₈`), and checks Blichfeldt's inequality at `E₈` and, in the
form `prop_shell_floor` takes it (`√(2⁸) = 2⁴`), at `Γ`. The universal hypothesis `hBlichfeldt` is
not proved here. -/
theorem main_result_hypotheses_satisfiable :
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
          (1 / 4 : ℝ) * ((⌊((1 : ℕ) : ℝ) * Real.sqrt (12 * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) / (1 : ℕ) ≤ ‖u‖ ^ 2 / 2) :=
  main_result_hypotheses_satisfiable_proof

end UpperBoundsChromaticNumbers
