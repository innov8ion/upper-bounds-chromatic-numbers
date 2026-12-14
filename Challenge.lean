module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Logic.Equiv.Fin.Basic

public section

/-!
# Challenge Statements — arXiv:2609.20436v1

Statements for *New upper bounds for the chromatic numbers of Euclidean spaces*
(L. L. Ivanov, N. V. Glushkova, `arXiv:2609.20436v1`): Sections 2, 3.1–3.2, 4, and 5.
-/

namespace UpperBoundsChromaticNumbers

@[expose] def IsProperIntervalColoring (n k : ℕ) (ℓ : ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin k) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), 1 ≤ dist x y → dist x y ≤ ℓ → c x ≠ c y
@[expose] def ChromaticIntervalLe (n k : ℕ) (ℓ : ℝ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n) → Fin k, IsProperIntervalColoring n k ℓ c
@[expose] def ChromaticLe (n k : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n) → Fin k,
    ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = 1 → c x ≠ c y
@[expose] def IsFullLattice (n : ℕ) (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
    (Λ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))
@[expose] def voronoiCell {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ b ∈ Λ, ‖x‖ ≤ ‖x - b‖}
@[expose] noncomputable def cellDist {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ voronoiCell Λ, ∃ y ∈ voronoiCell Λ, r = dist x (v + y)}
@[expose] noncomputable def sublatticeDist {n : ℕ}
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ Γ, v ≠ 0 ∧ r = cellDist Λ v}
@[expose] noncomputable def coveringRadius {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x => ‖x‖) '' voronoiCell Λ)
@[expose] noncomputable def minNorm {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ r = ‖v‖}
@[expose] noncomputable def coloringWidth {n : ℕ}
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sublatticeDist Λ Γ / Metric.diam (voronoiCell Λ)
@[expose] noncomputable def coveringRatio {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (2 * coveringRadius Λ) / minNorm Λ
@[expose] noncomputable def omegaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
@[expose] def hexCell : Set ℂ :=
  {z | ∀ a b : ℤ, ‖z‖ ≤ ‖z - ((a : ℂ) + (b : ℂ) * omegaC)‖}
@[expose] noncomputable def hexDist (z : ℂ) : ℝ := Metric.infDist z hexCell
@[expose] def IsEisensteinLattice {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFullLattice n Λ ∧ (∀ x, ω (ω x) + ω x + x = 0) ∧ (∀ x ∈ Λ, ω x ∈ Λ)
@[expose] noncomputable def eisensteinMul {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (a b : ℤ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (a : ℝ) • LinearMap.id + (b : ℝ) • ω.toLinearMap
@[expose] noncomputable def eisensteinSublattice {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (a b : ℤ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
  AddSubgroup.map (eisensteinMul ω a b).toAddMonoidHom Λ

@[expose] def D4Lattice : AddSubgroup (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | (∀ i, ∃ k : ℤ, x i = k) ∧ ∃ m : ℤ, ∑ i, x i = 2 * m}
  zero_mem' := ⟨fun i => ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, mx, hmx⟩ ⟨hy, my, hmy⟩
    refine ⟨fun i => ?_, ⟨mx + my, by simp only [PiLp.add_apply, Finset.sum_add_distrib, hmx, hmy, Int.cast_add]; ring⟩⟩
    obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro x ⟨hx, mx, hmx⟩
    refine ⟨fun i => ?_, ⟨-mx, by simp only [PiLp.neg_apply, Finset.sum_neg_distrib, hmx, Int.cast_neg]; ring⟩⟩
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by simp [ha]⟩

@[expose] def E6DualLattice : AddSubgroup (EuclideanSpace ℝ (Fin 6)) where
  carrier := {x | ∃ a0 b0 a1 b1 a2 b2 : ℤ,
    x 0 = (a0 : ℝ) - (b0 : ℝ) / 2 ∧ x 1 = Real.sqrt 3 / 2 * (b0 : ℝ) ∧
    x 2 = (a1 : ℝ) - (b1 : ℝ) / 2 ∧ x 3 = Real.sqrt 3 / 2 * (b1 : ℝ) ∧
    x 4 = (a2 : ℝ) - (b2 : ℝ) / 2 ∧ x 5 = Real.sqrt 3 / 2 * (b2 : ℝ) ∧
    (3 : ℤ) ∣ (a0 + b0 + a1 + b1 + a2 + b2)}
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, hd⟩
      ⟨c0, d0, c1, d1, c2, d2, g0, g1, g2, g3, g4, g5, gd⟩
    refine ⟨a0 + c0, b0 + d0, a1 + c1, b1 + d1, a2 + c2, b2 + d2,
      by simp [h0, g0]; ring, by simp [h1, g1]; ring, by simp [h2, g2]; ring,
      by simp [h3, g3]; ring, by simp [h4, g4]; ring, by simp [h5, g5]; ring, ?_⟩
    convert dvd_add hd gd using 1; ring
  neg_mem' := by
    rintro x ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, hd⟩
    refine ⟨-a0, -b0, -a1, -b1, -a2, -b2,
      by simp [h0]; ring, by simp [h1], by simp [h2]; ring,
      by simp [h3], by simp [h4]; ring, by simp [h5], ?_⟩
    convert dvd_neg.mpr hd using 1; ring

@[expose] def E8Lattice : AddSubgroup (EuclideanSpace ℝ (Fin 8)) where
  carrier := {x | ((∀ i, ∃ k : ℤ, x i = k) ∨ (∀ i, ∃ k : ℤ, x i = (k : ℝ) + 1 / 2)) ∧
    ∃ m : ℤ, ∑ i, x i = 2 * m}
  zero_mem' := ⟨Or.inl (fun i => ⟨0, by simp⟩), ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, mx, hmx⟩ ⟨hy, my, hmy⟩
    refine ⟨?_, ⟨mx + my, by simp only [PiLp.add_apply, Finset.sum_add_distrib, hmx, hmy, Int.cast_add]; ring⟩⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine Or.inl fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]⟩
    · refine Or.inr fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]; ring⟩
    · refine Or.inr fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]; ring⟩
    · refine Or.inl fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b + 1, by simp [ha, hb]; ring⟩
  neg_mem' := by
    rintro x ⟨hx, mx, hmx⟩
    refine ⟨?_, ⟨-mx, by simp only [PiLp.neg_apply, Finset.sum_neg_distrib, hmx, Int.cast_neg]; ring⟩⟩
    rcases hx with hx | hx
    · refine Or.inl fun i => ?_; obtain ⟨a, ha⟩ := hx i; exact ⟨-a, by simp [ha]⟩
    · refine Or.inr fun i => ?_; obtain ⟨a, ha⟩ := hx i; exact ⟨-a - 1, by simp [ha]; ring⟩

@[expose] def blockProj {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (x : EuclideanSpace ℝ (Fin (∑ j, ns j))) : EuclideanSpace ℝ (Fin (ns i)) :=
  WithLp.toLp 2 (fun k => x (finSigmaFinEquiv ⟨i, k⟩))

@[expose] def scaledOrthDirectSum {s : ℕ} (ns : Fin s → ℕ)
    (Λs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) : AddSubgroup (EuclideanSpace ℝ (Fin (∑ j, ns j))) where
  carrier := {x | ∀ i, ∃ v ∈ Λs i, blockProj ns i x = t i • v}
  zero_mem' := fun i => ⟨0, (Λs i).zero_mem, by ext k; simp [blockProj]⟩
  add_mem' := by
    intro x y hx hy i; rcases hx i with ⟨u, hu, hxu⟩; rcases hy i with ⟨v, hv, hyv⟩
    refine ⟨u + v, (Λs i).add_mem hu hv, ?_⟩
    ext k; have h1 := congr_arg (fun z => z k) hxu; have h2 := congr_arg (fun z => z k) hyv
    simp only [blockProj, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢; linarith
  neg_mem' := by
    intro x hx i; rcases hx i with ⟨u, hu, hxu⟩
    refine ⟨-u, (Λs i).neg_mem hu, ?_⟩
    ext k; have h1 := congr_arg (fun z => z k) hxu
    simp only [blockProj, PiLp.toLp_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢; linarith

/-- Proposition 2.1: If `d(Λ, Γ) > 1`, then `χ(ℝⁿ, [1, ℓ]) ≤ [Λ : Γ]` for all `1 ≤ ℓ < d(Λ, Γ)`. -/
theorem prop_width_criterion {n : ℕ} (hn : 0 < n)
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ)
    (hd : 1 < coloringWidth Λ Γ) :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < coloringWidth Λ Γ → ChromaticIntervalLe n (Γ.relIndex Λ) ℓ) ∧
      ChromaticLe n (Γ.relIndex Λ) := by sorry

/-- Lemma 2.2 (midpoint lemma): `D(v) = 2 dist(v/2, V₀)`. -/
theorem lem_midpoint {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    cellDist Λ v = 2 * Metric.infDist ((1 / 2 : ℝ) • v) (voronoiCell Λ) := by sorry

/-- Theorem 3.1, with the lattice coloring that proves it: a lattice pair in `ℝ⁴` of index `43`
and width above `1.00411` (refuting optimality of `49` among lattice colorings). -/
theorem thm_dim4_43 :
    (∃ Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 4)), IsFullLattice 4 Λ ∧ IsFullLattice 4 Γ ∧
      Γ ≤ Λ ∧ Γ.relIndex Λ = 43 ∧ 100411 / 100000 < coloringWidth Λ Γ) ∧
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ ≤ 100411 / 100000 → ChromaticIntervalLe 4 43 ℓ) ∧
      ChromaticLe 4 43 := by sorry

/-- Theorem 3.2, with the lattice coloring that proves it: a lattice pair in `ℝ⁵` of index `132`
and width above `101/100` (refuting optimality of `140` among lattice colorings). -/
theorem thm_dim5_132 :
    (∃ Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 5)), IsFullLattice 5 Λ ∧ IsFullLattice 5 Γ ∧
      Γ ≤ Λ ∧ Γ.relIndex Λ = 132 ∧ 101 / 100 < coloringWidth Λ Γ) ∧
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ ≤ 101 / 100 → ChromaticIntervalLe 5 132 ℓ) ∧
      ChromaticLe 5 132 := by sorry

/-- Proposition 4.1 (lower bound via projection onto a plane). -/
theorem prop_planar_lower {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) :
    (∀ w ∈ Λ, w ≠ 0 →
      (∀ x ∈ voronoiCell Λ, ∃ p ∈ Submodule.span ℝ ({w, ω w} : Set _),
        (∀ y ∈ Submodule.span ℝ ({w, ω w} : Set _), inner ℝ (x - p) y = 0) ∧
        ∀ a b : ℤ, ‖p‖ ≤ ‖p - eisensteinMul ω a b w‖) ∧
      ∀ a b : ℤ, ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ≤
        Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ)) ∧
    Real.sqrt (7 / 3) * minNorm Λ ≤ sublatticeDist Λ (eisensteinSublattice ω 3 1 Λ) := by sorry

/-- Proposition 4.3 (upper bound for shortest vectors of an Eisenstein lattice). -/
theorem prop_eisenstein_upper {n : ℕ} (hn : 0 < n)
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
      ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2)) := by sorry

/-- Theorem 4.4 (Eisenstein identity) and index formula `[Λ : α Λ] = |α|ⁿ`, for `α ≠ 0`. -/
theorem thm_eisenstein_identity {n : ℕ} (hn : 0 < n)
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
      sublatticeDist Λ (eisensteinSublattice ω m 0 Λ) = ((m : ℝ) - 1) * minNorm Λ) := by sorry

/-- Corollary 4.5 (`D₄`, `E₆*`, and `E₈` cases): each has `ρ = √2` and exact width `√(7/6)`. -/
theorem cor_exact_widths_D4_E6Dual_E8 :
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

/-- Proposition 4.6 (product rule for orthogonal direct sums of lattice colorings). -/
theorem prop_product_rule {s : ℕ} (hs : 0 < s) (ns : Fin s → ℕ) (hns : ∀ i, 0 < ns i)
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

/-- Theorem 4.7 (`ℝ¹⁰` case): `χ(ℝ¹⁰, [1, ℓ]) ≤ 45619` for all `1 ≤ ℓ < √(217/214)`. -/
theorem thm_dim10_45619 :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (217 / 214) → ChromaticIntervalLe 10 45619 ℓ) ∧
      ChromaticLe 10 45619 := by sorry

/-- Corollary 4.8 (`ℝ⁹` case): `χ(ℝ⁹, [1, ℓ]) ≤ 9604` for all `1 ≤ ℓ < √(63/61)`. -/
theorem cor_dim9_9604 :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (63 / 61) → ChromaticIntervalLe 9 9604 ℓ) ∧
      ChromaticLe 9 9604 := by sorry

/-- Lemma 5.1 (inradius bound): `D(v) ≤ ‖v‖ - λ₁(Λ)` for `‖v‖ ≥ λ₁(Λ)`. -/
theorem lem_inradius {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (hΛ : IsFullLattice n Λ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : minNorm Λ ≤ ‖v‖) :
    cellDist Λ v ≤ ‖v‖ - minNorm Λ := by sorry

/-- Proposition 5.2 (shell floor). -/
theorem prop_shell_floor {n : ℕ} (hn : 0 < n)
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ)
    (γ sStar : ℝ) (hγ : 0 < γ) (hs : 0 < sStar)
    (hHermite : minNorm Γ ^ n ≤ Real.sqrt (γ ^ n) * ZLattice.covolume Γ.toIntSubmodule)
    (hShell : ∀ v ∈ Λ, v ≠ 0 → ‖v‖ ^ 2 < sStar → cellDist Λ v < Metric.diam (voronoiCell Λ))
    (hProp : 1 ≤ coloringWidth Λ Γ) :
    Real.sqrt (sStar ^ n) / (Real.sqrt (γ ^ n) * ZLattice.covolume Λ.toIntSubmodule) ≤
      (Γ.relIndex Λ : ℝ) := by sorry

/-- Lemma 5.3 (radial witness). -/
theorem lem_radial_witness {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (hΛ : IsFullLattice n Λ)
    (e : ℕ) (he : 0 < e)
    (hInt : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, inner ℝ x y = (k : ℝ) / (e : ℝ))
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Λ) (N : ℝ) (hN : ‖v‖ ^ 2 = N)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hShell : ∀ u ∈ Λ, u ≠ 0 → ‖u‖ ^ 2 < 4 * s ^ 2 * N →
      s * ((⌊(e : ℝ) * Real.sqrt (N * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) / (e : ℝ) ≤ ‖u‖ ^ 2 / 2) :
    s • v ∈ voronoiCell Λ ∧ cellDist Λ v ≤ (1 - 2 * s) * Real.sqrt N := by sorry

/-- Theorem 5.4, for full-rank sublattices `Γ ≤ E₈` of width at least `1`: their index is at
least `2401`, and some sublattice of index `2401` has width above `1`. Conditional on
Blichfeldt's theorem `γ₈ ≤ 2`. -/
theorem thm_e8_floor
    (hBlichfeldt : ∀ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 8)),
      IsFullLattice 8 Γ → minNorm Γ ^ 8 ≤ (2 : ℝ) ^ 4 * ZLattice.covolume Γ.toIntSubmodule) :
    (∀ Γ ≤ E8Lattice, IsFullLattice 8 Γ → 1 ≤ coloringWidth E8Lattice Γ →
      2401 ≤ Γ.relIndex E8Lattice) ∧
    (∃ Γ ≤ E8Lattice, IsFullLattice 8 Γ ∧ 1 < coloringWidth E8Lattice Γ ∧
      Γ.relIndex E8Lattice = 2401) := by sorry

end UpperBoundsChromaticNumbers
