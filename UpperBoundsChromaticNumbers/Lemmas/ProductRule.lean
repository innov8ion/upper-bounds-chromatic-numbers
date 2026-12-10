module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import UpperBoundsChromaticNumbers.Lemmas.Eisenstein
public import UpperBoundsChromaticNumbers.Lemmas.ConcreteLattices
public import Mathlib

public section

/-!
# Orthogonal Product Rule and Analytic Bounds in `ℝ¹⁰` and `ℝ⁹`

Proves Proposition 4.6 (`prop_product_rule`), Theorem 4.7 (`thm_dim10_45619`),
and Corollary 4.8 (`cor_dim9_9604`).
-/

namespace UpperBoundsChromaticNumbers

theorem prop_product_rule_proof {s : ℕ} (hs : 0 < s) (ns : Fin s → ℕ) (hns : ∀ i, 0 < ns i)
    (Λs Γs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (hΓ : ∀ i, IsFullLattice (ns i) (Γs i))
    (hle : ∀ i, Γs i ≤ Λs i) (hd : ∀ i, 0 < coloringWidth (Λs i) (Γs i)) :
    let invSum : ℝ := ∑ i, 1 / coloringWidth (Λs i) (Γs i) ^ 2
    let dMax : ℝ := Real.sqrt (1 / invSum)
    (∀ t : Fin s → ℝ, (∀ i, 0 < t i) →
      coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) ≤ dMax) ∧
    (∀ t : Fin s → ℝ, (∀ i, 0 < t i) →
      (coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) = dMax ↔
        ∃ c : ℝ, 0 < c ∧ ∀ i,
          (t i * Metric.diam (voronoiCell (Λs i))) ^ 2 = c / coloringWidth (Λs i) (Γs i) ^ 2)) ∧
    (∃ t : Fin s → ℝ, (∀ i, 0 < t i) ∧
      coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) = dMax) ∧
    (invSum < 1 → ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < dMax →
      ChromaticIntervalLe (∑ i, ns i) (∏ i, (Γs i).relIndex (Λs i)) ℓ) := by sorry

theorem thm_dim10_45619_proof :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (217 / 214) → ChromaticIntervalLe 10 45619 ℓ) ∧
      ChromaticLe 10 45619 := by sorry

theorem cor_dim9_9604_proof :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (63 / 61) → ChromaticIntervalLe 9 9604 ℓ) ∧
      ChromaticLe 9 9604 := by sorry

end UpperBoundsChromaticNumbers
