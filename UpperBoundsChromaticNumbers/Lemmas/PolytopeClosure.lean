module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import Mathlib

public section

/-!
# Soundness of Rational 1-Skeleton & Supporting-Vector Certificates

Proves the general soundness theorems used by `Cert/Dim4Cert.lean` and `Cert/Dim5Cert.lean`:
1. Explicit Cholesky Gram-matrix embedding of `(ℤⁿ, G / S)` into `EuclideanSpace ℝ (Fin n)`.
2. 1-skeleton normal-cone closure via Hahn–Banach separation (`voronoiCell` radius bound).
3. Integer Cholesky Fincke–Pohst window completeness + Cauchy–Schwarz supporting-vector
   lower bound on `sublatticeDist`.
4. Sublattice index `|det B|` and assembly into lattice-pair width & interval chromatic bounds.
-/

namespace UpperBoundsChromaticNumbers

/-! ### Kernel-Friendly Certificate Checkers (Tree + Integer Arithmetic) -/

inductive CertTree (α : Type) where
  | empty : CertTree α
  | leaf : α → CertTree α
  | node : Nat → CertTree α → CertTree α → CertTree α

def CertTree.get? {α : Type} : CertTree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, k => if Nat.beq k 0 then some x else none
  | .node m l r, k => if Nat.blt k m then l.get? k else r.get? (k - m)

def intEq (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.beq x y
  | .negSucc x, .negSucc y => Nat.beq x y
  | _, _ => false

def intLe (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.ble x y
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc x, .negSucc y => Nat.ble y x

def intLt (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.blt x y
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc x, .negSucc y => Nat.blt y x

/-- Abstract 1-skeleton normal-cone closure theorem: if `V` is a finite nonempty set of points
in `ℝⁿ` with `‖v‖ ≤ R` for all `v ∈ V`, and every `v ∈ V` has `n` active half-spaces
`⟨aⱼ, x⟩ ≤ bⱼ` (`⟨aⱼ, v⟩ = bⱼ`) and `n` neighbor points `w₀, …, w_{n-1} ∈ V` satisfying
`⟨aⱼ, wₖ⟩ = bⱼ` for `j ≠ k` and `⟨aⱼ, wⱼ⟩ < bⱼ`, then every `x ∈ P` satisfies `‖x‖ ≤ R`. -/
theorem polytope_norm_le_of_one_skeleton_closure {n : ℕ}
    {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {N : ℕ} (hN : 0 < N) (V : Fin N → EuclideanSpace ℝ (Fin n))
    (act : Fin N → Fin n → Fin m) (nbr : Fin N → Fin n → Fin N)
    {R : ℝ} (hR : 0 ≤ R)
    (hNorm : ∀ k : Fin N, ‖V k‖ ≤ R)
    (hAct : ∀ k : Fin N, ∀ j : Fin n, inner ℝ (a (act k j)) (V k) = b (act k j))
    (hNbrEq : ∀ k : Fin N, ∀ j t : Fin n, j ≠ t →
      inner ℝ (a (act k j)) (V (nbr k t)) = b (act k j))
    (hNbrLt : ∀ k : Fin N, ∀ j : Fin n,
      inner ℝ (a (act k j)) (V (nbr k j)) < b (act k j))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin m, inner ℝ (a i) x ≤ b i) :
    ‖x‖ ≤ R := by
  by_cases hn0 : n = 0
  · subst hn0
    have hx0 : x = 0 := Subsingleton.elim x 0
    simpa [hx0] using hR
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let C : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (Set.range V)
    have hC_sub : C ⊆ Metric.closedBall 0 R := by
      refine convexHull_min ?_ (convex_closedBall 0 R)
      rintro y ⟨k, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hNorm k
    suffices hxC : x ∈ C by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC_sub hxC
    by_contra hx_not
    have hC_conv : Convex ℝ C := convex_convexHull ℝ (Set.range V)
    have hC_closed : IsClosed C :=
      (Set.Finite.isCompact_convexHull ℝ (Set.finite_range V)).isClosed
    obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hx_not
    let c : EuclideanSpace ℝ (Fin n) :=
      -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hc_apply : ∀ z, inner ℝ c z = -f z := fun z => by
      simp [c, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    obtain ⟨k, _, hk_max⟩ :=
      Finset.univ.exists_max_image (fun k : Fin N => inner ℝ c (V k)) Finset.univ_nonempty
    let d : Fin n → EuclideanSpace ℝ (Fin n) := fun t => V (nbr k t) - V k
    let α : Fin n → ℝ := fun j => inner ℝ (a (act k j)) (d j)
    have hα_neg : ∀ j, α j < 0 := fun j => by
      dsimp [α, d]
      rw [inner_sub_right, hAct k j]
      exact sub_neg.mpr (hNbrLt k j)
    have h_ortho : ∀ j t : Fin n, j ≠ t → inner ℝ (a (act k j)) (d t) = 0 := fun j t hjt => by
      dsimp [d]
      rw [inner_sub_right, hAct k j, hNbrEq k j t hjt, sub_self]
    have hli : LinearIndependent ℝ (fun j : Fin n => a (act k j)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg t
      have h0 : inner ℝ (∑ j, g j • a (act k j)) (d t) = 0 := by rw [hg, inner_zero_left]
      rw [sum_inner] at h0
      have hsum : ∑ j : Fin n, inner ℝ (g j • a (act k j)) (d t) = g t * α t := by
        rw [Finset.sum_eq_single t
          (fun j _ hjt => by rw [real_inner_smul_left, h_ortho j t hjt, mul_zero])
          (fun h => absurd (Finset.mem_univ t) h), real_inner_smul_left]
      rw [hsum] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_lt (hα_neg t))
    let B : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    let μ : Fin n → ℝ := B.repr c
    have hc_eq : c = ∑ j, μ j • a (act k j) := by
      simpa [μ, B] using (B.sum_repr c).symm
    have hμ_nonneg : ∀ t : Fin n, 0 ≤ μ t := fun t => by
      have hct : inner ℝ c (d t) ≤ 0 := by
        dsimp [d]
        rw [inner_sub_right]
        exact sub_nonpos.mpr (hk_max (nbr k t) (Finset.mem_univ _))
      have hinner_ct : inner ℝ c (d t) = μ t * α t := by
        conv_lhs => rw [hc_eq, sum_inner]
        rw [Finset.sum_eq_single t
          (fun j _ hjt => by rw [real_inner_smul_left, h_ortho j t hjt, mul_zero])
          (fun h => absurd (Finset.mem_univ t) h), real_inner_smul_left]
      rw [hinner_ct] at hct
      exact nonneg_of_mul_nonpos_left hct (hα_neg t)
    have hcx_le : inner ℝ c x ≤ inner ℝ c (V k) := by
      have h1 : inner ℝ c x = ∑ j, μ j * inner ℝ (a (act k j)) x := by
        conv_lhs => rw [hc_eq, sum_inner]
        simp [real_inner_smul_left]
      have h2 : inner ℝ c (V k) = ∑ j, μ j * b (act k j) := by
        conv_lhs => rw [hc_eq, sum_inner]
        simp [real_inner_smul_left, hAct k]
      rw [h1, h2]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hx (act k j)) (hμ_nonneg j)
    have hVkC : V k ∈ C := subset_convexHull ℝ (Set.range V) ⟨k, rfl⟩
    have hlt_u : inner ℝ c (V k) < -u := by
      rw [hc_apply]
      exact neg_lt_neg (hfb (V k) hVkC)
    have hu_lt : -u < inner ℝ c x := by
      rw [hc_apply]
      exact neg_lt_neg hfx
    linarith

/-- Supporting-vector Cauchy–Schwarz lower bound on `cellDist Λ v`:
if `u = ∑ cⱼ bⱼ` (`cⱼ ≥ 0`, `bⱼ ∈ Λ`), `h = ∑ cⱼ ‖bⱼ‖²`, and `Δ = ⟨v, u⟩ - h ≥ 0`,
then `cellDist Λ v ^ 2 * ‖u‖ ^ 2 ≥ Δ ^ 2`. -/
theorem cellDist_sq_mul_ge_of_supporting_vec {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n))
    {r : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n)) (hb : ∀ j, b j ∈ Λ)
    (c : Fin r → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hΔ : 0 ≤ inner ℝ v (∑ j, c j • b j) - ∑ j, c j * ‖b j‖ ^ 2) :
    (inner ℝ v (∑ j, c j • b j) - ∑ j, c j * ‖b j‖ ^ 2) ^ 2 ≤
      cellDist Λ v ^ 2 * ‖∑ j, c j • b j‖ ^ 2 := by
  set u : EuclideanSpace ℝ (Fin n) := ∑ j, c j • b j
  set h : ℝ := ∑ j, c j * ‖b j‖ ^ 2
  set Δ : ℝ := inner ℝ v u - h
  have hxy_le : ∀ x ∈ voronoiCell Λ, ∀ y ∈ voronoiCell Λ, inner ℝ (x - y) u ≤ h := by
    intro x hx y hy
    have hy' : -y ∈ voronoiCell Λ := voronoiCell_neg_mem hy
    rw [voronoiCell_mem_iff_inner] at hx hy'
    have hsum : inner ℝ (x - y) u = ∑ j, c j * inner ℝ (x - y) (b j) := by
      dsimp [u]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
    rw [hsum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hx_j : 2 * inner ℝ x (b j) ≤ ‖b j‖ ^ 2 := hx (b j) (hb j)
    have hy_j : 2 * inner ℝ (-y) (b j) ≤ ‖b j‖ ^ 2 := hy' (b j) (hb j)
    have hdiff : inner ℝ (x - y) (b j) ≤ ‖b j‖ ^ 2 := by
      have : inner ℝ (x - y) (b j) = inner ℝ x (b j) + inner ℝ (-y) (b j) := by
        rw [sub_eq_add_neg, inner_add_left]
      linarith
    exact mul_le_mul_of_nonneg_left hdiff (hc j)
  by_cases hu0 : ‖u‖ = 0
  · have h_zero : u = 0 := norm_eq_zero.mp hu0
    have hh_nonneg : 0 ≤ h := Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (sq_nonneg _)
    have hΔ_le : Δ ≤ 0 := by
      dsimp [Δ]
      rw [h_zero, inner_zero_right, zero_sub]
      linarith
    have hΔ_eq : Δ = 0 := le_antisymm hΔ_le hΔ
    simp [hΔ_eq, hu0]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hle_dist : Δ / ‖u‖ ≤ cellDist Λ v := by
      refine le_csInf ⟨dist 0 (v + 0), 0, voronoiCell_zero_mem Λ, 0, voronoiCell_zero_mem Λ, rfl⟩ ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [div_le_iff₀ hu_pos]
      have h1 : Δ ≤ inner ℝ (v + y - x) u := by
        dsimp [Δ]
        have heq : inner ℝ (v + y - x) u = inner ℝ v u - inner ℝ (x - y) u := by
          rw [show v + y - x = v - (x - y) by abel, inner_sub_left]
        linarith [hxy_le x hx y hy]
      have h2 : inner ℝ (v + y - x) u ≤ ‖v + y - x‖ * ‖u‖ := real_inner_le_norm _ _
      have h3 : ‖v + y - x‖ = dist x (v + y) := by
        rw [dist_eq_norm, norm_sub_rev]
      rw [h3] at h2
      linarith
    have hmul : Δ ≤ cellDist Λ v * ‖u‖ := (div_le_iff₀ hu_pos).mp hle_dist
    have hsq : Δ ^ 2 ≤ (cellDist Λ v * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ hΔ hmul 2
    simpa [mul_pow] using hsq

/-- Explicit Cholesky Gram-matrix embedding: given symmetric integer Gram matrix `G`,
integer Cholesky factorization `Q_chol * G = Uᵀ diag(d) U` with `Q_chol > 0`, `d k > 0`,
`U` upper triangular with `U k k > 0`, and scale `S > 0`, there exists a linear equivalence
`Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` with `inner ℝ (Φ x) (Φ y) = (xᵀ G y) / S`. -/
theorem exists_cholesky_embedding {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ)
    (Q_chol : ℤ) (hQ : 0 < Q_chol)
    (d : Fin n → ℤ) (hd : ∀ k, 0 < d k)
    (U : Matrix (Fin n) (Fin n) ℤ)
    (hU_tri : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, 0 < U k k)
    (hChol : ∀ i j : Fin n, Q_chol * G i j = ∑ k : Fin n, d k * U k i * U k j)
    (S : ℝ) (hS : 0 < S) :
    ∃ Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x y : Fin n → ℝ,
        inner ℝ (Φ x) (Φ y) = (∑ i, ∑ j, x i * (G i j : ℝ) * y j) / S := by
  let c : Fin n → ℝ := fun k => Real.sqrt ((d k : ℝ) / ((Q_chol : ℝ) * S))
  have hQS_pos : 0 < (Q_chol : ℝ) * S := mul_pos (Int.cast_pos.mpr hQ) hS
  have hc_pos : ∀ k : Fin n, 0 < c k := fun k =>
    Real.sqrt_pos.mpr (div_pos (Int.cast_pos.mpr (hd k)) hQS_pos)
  have hc_sq : ∀ k : Fin n, c k * c k = (d k : ℝ) / ((Q_chol : ℝ) * S) := fun k =>
    Real.mul_self_sqrt (le_of_lt (div_pos (Int.cast_pos.mpr (hd k)) hQS_pos))
  let L : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => WithLp.toLp 2 (fun k => c k * ∑ j : Fin n, (U k j : ℝ) * x j)
      map_add' := fun x y => by
        ext k
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext k
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
          Pi.smul_apply, mul_left_comm, ← Finset.mul_sum] }
  have hinner : ∀ x y : Fin n → ℝ,
      inner ℝ (L x) (L y) = (∑ i, ∑ j, x i * (G i j : ℝ) * y j) / S := fun x y => by
    have hL_inner : inner ℝ (L x) (L y) =
        ∑ k : Fin n, (c k * ∑ i : Fin n, (U k i : ℝ) * x i) *
          (c k * ∑ j : Fin n, (U k j : ℝ) * y j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [L, RCLike.inner_apply, mul_comm]
    rw [hL_inner]
    have hrewrite :
        ∑ k : Fin n, (c k * ∑ i : Fin n, (U k i : ℝ) * x i) *
          (c k * ∑ j : Fin n, (U k j : ℝ) * y j) =
        (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x i * ((d k : ℝ) * (U k i : ℝ) * (U k j : ℝ)) * y j) / ((Q_chol : ℝ) * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (c k * ∑ i : Fin n, (U k i : ℝ) * x i) *
          (c k * ∑ j : Fin n, (U k j : ℝ) * y j) =
          ((d k : ℝ) / ((Q_chol : ℝ) * S)) *
            ((∑ i : Fin n, (U k i : ℝ) * x i) * (∑ j : Fin n, (U k j : ℝ) * y j)) := by
        calc (c k * ∑ i, (U k i : ℝ) * x i) * (c k * ∑ j, (U k j : ℝ) * y j)
            = (c k * c k) * ((∑ i, (U k i : ℝ) * x i) * (∑ j, (U k j : ℝ) * y j)) := by ring
          _ = ((d k : ℝ) / ((Q_chol : ℝ) * S)) *
              ((∑ i, (U k i : ℝ) * x i) * (∑ j, (U k j : ℝ) * y j)) := by rw [hc_sq k]
      rw [h1, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hrewrite]
    rw [Finset.sum_comm]
    have hswap :
        (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          x i * ((d k : ℝ) * (U k i : ℝ) * (U k j : ℝ)) * y j) =
        ∑ i : Fin n, ∑ j : Fin n, x i * ((Q_chol : ℝ) * (G i j : ℝ)) * y j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hchol_ij : (Q_chol : ℝ) * (G i j : ℝ) =
          ∑ k : Fin n, (d k : ℝ) * (U k i : ℝ) * (U k j : ℝ) := by
        exact_mod_cast hChol i j
      rw [hchol_ij, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap]
    have hpull :
        (∑ i : Fin n, ∑ j : Fin n, x i * ((Q_chol : ℝ) * (G i j : ℝ)) * y j) =
        (Q_chol : ℝ) * (∑ i : Fin n, ∑ j : Fin n, x i * (G i j : ℝ) * y j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hpull]
    have hQne : (Q_chol : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hQ)
    field_simp [hQne]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hne : (Finset.univ.filter fun i : Fin n => x i ≠ 0).Nonempty := by
      rw [Finset.filter_nonempty_iff]
      by_contra hnone
      push Not at hnone
      exact hx0 (funext fun i => hnone i (Finset.mem_univ i))
    let k : Fin n := (Finset.univ.filter fun i : Fin n => x i ≠ 0).max' hne
    have hk_mem : k ∈ Finset.univ.filter fun i : Fin n => x i ≠ 0 := Finset.max'_mem _ hne
    have hxk_ne : x k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hgt_zero : ∀ j : Fin n, k < j → x j = 0 := fun j hj => by
      by_contra hxj
      have hj_mem : j ∈ Finset.univ.filter fun i : Fin n => x i ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      exact absurd (Finset.le_max' _ j hj_mem) (not_le_of_gt hj)
    have hLxk : (L x) k = 0 := by rw [hx]; rfl
    have hsum_k : ∑ j : Fin n, (U k j : ℝ) * x j = (U k k : ℝ) * x k := by
      refine Finset.sum_eq_single k ?_ (fun h => absurd (Finset.mem_univ k) h)
      intro j _ hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have hU0 : U k j = 0 := hU_tri k j hlt
        simp [hU0]
      · exact absurd rfl hjk
      · simp [hgt_zero j hgt]
    have hprod0 : c k * ((U k k : ℝ) * x k) = 0 := by
      have h0 : c k * ∑ j : Fin n, (U k j : ℝ) * x j = 0 := by
        simpa [L] using hLxk
      rwa [hsum_k] at h0
    have hUk_ne : (U k k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (hU_diag k))
    have hck_ne : c k ≠ 0 := ne_of_gt (hc_pos k)
    rcases mul_eq_zero.mp hprod0 with hc0 | hux0
    · exact hck_ne hc0
    · rcases mul_eq_zero.mp hux0 with hu0 | hx0'
      · exact hUk_ne hu0
      · exact hxk_ne hx0'
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, hinner⟩

/-- The image under `Φ` of the integer span of the rows of `B` has index `|det B|` in `Φ(ℤⁿ)`
when `det B ≠ 0`. -/
theorem relIndex_intMatrix_eq_natAbs_det {n : ℕ}
    (Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℤ) (hdet : B.det ≠ 0) :
    let Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
      AddSubgroup.map Φ.toAddMonoidHom (Submodule.span ℤ (Set.range (Pi.single · (1 : ℝ)))).toAddSubgroup
    let Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
      AddSubgroup.map Φ.toAddMonoidHom
        (Submodule.span ℤ (Set.range (fun i : Fin n => fun j : Fin n => (B i j : ℝ)))).toAddSubgroup
    IsFullLattice n Λ ∧ IsFullLattice n Γ ∧ Γ ≤ Λ ∧ Γ.relIndex Λ = B.det.natAbs := by
  intro Λ Γ
  let e : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let bΛ : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := e.map Φ
  have hΛ_eq : (Λ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ (Set.range bΛ) : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [Λ, SetLike.mem_coe, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      show Φ y ∈ Submodule.span ℤ (Set.range bΛ)
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, by simp [bΛ, e, Pi.basisFun_apply]⟩
      | zero => simp
      | add _ _ _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
      | smul k _ _ ha => simpa only [map_zsmul] using Submodule.smul_mem _ k ha
    · intro hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        refine ⟨Pi.single i (1 : ℝ), Submodule.subset_span ⟨i, rfl⟩, ?_⟩
        simp [bΛ, e]
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero Φ⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        exact ⟨u + v, Submodule.add_mem _ hu hv, map_add Φ u v⟩
      | smul k _ _ ha =>
        rcases ha with ⟨u, hu, rfl⟩
        exact ⟨k • u, Submodule.smul_mem _ k hu, map_zsmul Φ k u⟩
  have hΛ : IsFullLattice n Λ := ⟨bΛ, hΛ_eq⟩
  let B_real : Matrix (Fin n) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hB_det_eq : B_real.det = (B.det : ℝ) := by
    simpa [B_real] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hB_det_ne : B_real.det ≠ 0 := by
    rw [hB_det_eq]
    exact Int.cast_ne_zero.mpr hdet
  have hB_unit : IsUnit B_real.det := isUnit_iff_ne_zero.mpr hB_det_ne
  let M0 : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := Matrix.vecMulLinear B_real
      invFun := Matrix.vecMulLinear B_real⁻¹
      left_inv := fun v => by
        change Matrix.vecMul (Matrix.vecMul v B_real) B_real⁻¹ = v
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hB_unit, Matrix.vecMul_one]
      right_inv := fun v => by
        change Matrix.vecMul (Matrix.vecMul v B_real⁻¹) B_real = v
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB_unit, Matrix.vecMul_one] }
  let M : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Φ.symm.trans M0).trans Φ
  let bΓ : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := bΛ.map M
  have hbΓ_apply : ∀ i : Fin n, bΓ i = Φ (fun j : Fin n => (B i j : ℝ)) := fun i => by
    have hM0 : M0 (e i) = fun j : Fin n => (B i j : ℝ) := by
      ext j
      simp [M0, e, Matrix.vecMul, dotProduct, B_real, Pi.single_apply]
    simp [bΓ, bΛ, M, hM0]
  have hΓ_eq : (Γ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ (Set.range bΓ) : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [Γ, SetLike.mem_coe, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      show Φ y ∈ Submodule.span ℤ (Set.range bΓ)
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, hbΓ_apply i⟩
      | zero => simp
      | add _ _ _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
      | smul k _ _ ha => simpa only [map_zsmul] using Submodule.smul_mem _ k ha
    · intro hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        exact ⟨fun j => (B i j : ℝ), Submodule.subset_span ⟨i, rfl⟩, (hbΓ_apply i).symm⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero Φ⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        exact ⟨u + v, Submodule.add_mem _ hu hv, map_add Φ u v⟩
      | smul k _ _ ha =>
        rcases ha with ⟨u, hu, rfl⟩
        exact ⟨k • u, Submodule.smul_mem _ k hu, map_zsmul Φ k u⟩
  have hΓ : IsFullLattice n Γ := ⟨bΓ, hΓ_eq⟩
  have hle : Γ ≤ Λ := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      dsimp only
      have hvec : (fun j : Fin n => (B i j : ℝ)) =
          ∑ j : Fin n, B i j • Pi.single j (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (B i j) (Submodule.subset_span ⟨j, rfl⟩)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul k _ _ ha => exact Submodule.smul_mem _ k ha
  refine ⟨hΛ, hΓ, hle, ?_⟩
  have := isFullLattice_discrete hΛ
  have := isFullLattice_isZLattice hΛ
  have := isFullLattice_discrete hΓ
  have := isFullLattice_isZLattice hΓ
  have hcovΛ : ZLattice.covolume Λ.toIntSubmodule =
      MeasureTheory.volume.real (ZSpan.fundamentalDomain bΛ) := by
    have hΛ_sub : Λ.toIntSubmodule = Submodule.span ℤ (Set.range bΛ) :=
      SetLike.coe_injective (by rw [AddSubgroup.coe_toIntSubmodule, hΛ_eq])
    rw [hΛ_sub]
    exact ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain bΛ _)
  have hcovΓ : ZLattice.covolume Γ.toIntSubmodule =
      MeasureTheory.volume.real (ZSpan.fundamentalDomain bΓ) := by
    have hΓ_sub : Γ.toIntSubmodule = Submodule.span ℤ (Set.range bΓ) :=
      SetLike.coe_injective (by rw [AddSubgroup.coe_toIntSubmodule, hΓ_eq])
    rw [hΓ_sub]
    exact ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain bΓ _)
  have hdom : ZSpan.fundamentalDomain bΓ =
      (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) '' ZSpan.fundamentalDomain bΛ := by
    ext z
    simp only [bΓ, ZSpan.mem_fundamentalDomain, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.coe_coe, Set.mem_image]
    constructor
    · intro hz
      exact ⟨M.symm z, hz, M.apply_symm_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  have hdetM : LinearMap.det (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (B.det : ℝ) := by
    have h1 : (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        Φ.toLinearMap ∘ₗ (M0 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘ₗ Φ.symm.toLinearMap := rfl
    rw [h1, LinearMap.det_conj]
    rw [← LinearMap.det_toMatrix e]
    have hmat : LinearMap.toMatrix e e (M0 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = B_real.transpose := by
      ext i j
      simp [M0, e, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    rw [hmat, Matrix.det_transpose, hB_det_eq]
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain bΓ) =
      ENNReal.ofReal |(B.det : ℝ)| * MeasureTheory.volume (ZSpan.fundamentalDomain bΛ) := by
    rw [hdom, MeasureTheory.Measure.addHaar_image_linearMap, hdetM]
  have hcov_eq : ZLattice.covolume Γ.toIntSubmodule =
      |(B.det : ℝ)| * ZLattice.covolume Λ.toIntSubmodule := by
    rw [hcovΓ, hcovΛ, MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def, hvol,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hsub_eq := isFullLattice_covolume_sublattice hΛ hΓ hle
  have hpos := isFullLattice_covolume_pos hΛ
  have hcast : (Γ.relIndex Λ : ℝ) = (B.det.natAbs : ℝ) := by
    have h1 : (Γ.relIndex Λ : ℝ) = |(B.det : ℝ)| := by
      nlinarith
    rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact Nat.cast_injective hcast

/-! ### Kernel-Friendly Certificate Structures & Checkers -/

@[expose] def zEq (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.beq x y
  | .negSucc x, .negSucc y => Nat.beq x y
  | _, _ => false

@[expose] def zLe (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.ble x y
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc x, .negSucc y => Nat.ble y x

@[expose] def zLt (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.blt x y
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc x, .negSucc y => Nat.blt y x

@[expose] def certGet? {α : Type} : CertTree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, k => if Nat.beq k 0 then some x else none
  | .node m l r, k => if Nat.blt k m then certGet? l k else certGet? r (k - m)

@[expose] def listGetInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetInt xs k

@[expose] def natListGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => natListGet xs k

@[expose] def rowListGet : List (List Int) → Nat → List Int
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, k + 1 => rowListGet xs k

@[expose] def listDropInt : Nat → List Int → List Int
  | 0, xs => xs
  | _, [] => []
  | k + 1, _ :: xs => listDropInt k xs

@[expose] def listZero : Nat → List Int
  | 0 => []
  | k + 1 => 0 :: listZero k

@[expose] def listDot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + listDot xs ys
  | _, _ => 0

@[expose] def listNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: listNeg xs

@[expose] def listAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys
  | _, _ => []

@[expose] def listScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: listScale c xs

@[expose] def matVecInt : List (List Int) → List Int → List Int
  | [], _ => []
  | row :: rows, v => listDot row v :: matVecInt rows v

@[expose] def quadInt (G : List (List Int)) (v : List Int) : Int :=
  listDot v (matVecInt G v)

@[expose] def vecMatInt : List Int → List (List Int) → List Int
  | [y], [row] => listScale y row
  | y :: ys, row :: rows => listAdd (listScale y row) (vecMatInt ys rows)
  | _, _ => []

@[expose] def vecMatIntAccum : List Int → List (List Int) → List Int → List Int
  | c :: cs, b :: bs, acc => vecMatIntAccum cs bs (listAdd acc (listScale c b))
  | _, _, acc => acc

@[expose] def intListEq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => zEq x y && intListEq xs ys
  | _, _ => false

@[expose] def intListAllZero : List Int → Bool
  | [] => true
  | x :: xs => zEq x 0 && intListAllZero xs

@[expose] def natListMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || natListMem x ys

@[expose] def natFlipParity (x : Nat) : Nat :=
  if Nat.beq (x % 2) 1 then x - 1 else x + 1

@[expose] def natAll : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => natAll k f && f k

@[expose] def allRowsLen (n : Nat) : List (List Int) → Bool
  | [] => true
  | b :: bs => Nat.beq b.length n && allRowsLen n bs

@[expose] def allIntNonneg : List Int → Bool
  | [] => true
  | c :: cs => zLe 0 c && allIntNonneg cs

@[expose] def allIntPos : List Int → Bool
  | [] => true
  | d :: ds => zLt 0 d && allIntPos ds

@[expose] def kktQuadSum (G : List (List Int)) : List (List Int) → List Int → Int
  | b :: bs, c :: cs => c * quadInt G b + kktQuadSum G bs cs
  | _, _ => 0

structure FacetEntry where
  b : List Int
  a : List Int
  r : Int

structure VertEntry where
  p : List Int
  q : Int
  acts : List Nat
  nbrs : List Nat

structure KKTEntry where
  bs : List (List Int)
  cs : List Int

inductive FPTree where
  | zero : FPTree
  | leaf (certIdx : Nat) (neg : Bool) : FPTree
  | prune : FPTree
  | branch (lo hi : Int) (children : List (Int × FPTree)) : FPTree

@[expose] def checkFacets (n m : Nat) (G : List (List Int)) (facets : CertTree FacetEntry) : Bool :=
  Nat.beq G.length n &&
  natAll n (fun i => Nat.beq (rowListGet G i).length n) &&
  natAll m fun i =>
    match certGet? facets i with
    | none => false
    | some ⟨fb, fa, fr⟩ =>
      Nat.beq fb.length n &&
      Nat.beq fa.length n &&
      intListEq fa (matVecInt G fb) &&
      zEq fr (listDot fb fa)

@[expose] def checkVerts (n m K : Nat) (G : List (List Int)) (R_num R_den : Int)
    (facets : CertTree FacetEntry) (verts : CertTree VertEntry) : Bool :=
  Nat.blt 0 K &&
  Nat.blt 0 m &&
  natAll K fun k =>
    match certGet? verts k with
    | none => false
    | some ⟨vp, vq, vacts, vnbs⟩ =>
      Nat.beq vp.length n &&
      zLt 0 vq &&
      Nat.beq vacts.length n &&
      Nat.beq vnbs.length n &&
      zLe (R_den * quadInt G vp) (R_num * vq * vq) &&
      natAll n fun j =>
        let fi := natListGet vacts j
        let w := natListGet vnbs j
        Nat.blt fi (2 * m) &&
        Nat.blt w (2 * K) &&
        match certGet? facets (fi / 2), certGet? verts (w / 2) with
        | some ⟨_, fa, fr⟩, some ⟨nvp, nvq, nvacts, _⟩ =>
          let fodd := Nat.beq (fi % 2) 1
          let wodd := Nat.beq (w % 2) 1
          let dp := listDot fa vp
          let sdp := if fodd then -dp else dp
          let dw := listDot fa nvp
          let flip := match fodd, wodd with
            | true, false => true
            | false, true => true
            | _, _ => false
          let sdw := if flip then -dw else dw
          zEq (2 * sdp) (fr * vq) &&
          zLt (2 * sdw) (fr * nvq) &&
          natAll n fun t =>
            if Nat.beq t j then true
            else
              let ft := natListGet vacts t
              let req := if wodd then natFlipParity ft else ft
              natListMem req nvacts
        | _, _ => false

@[expose] def checkKKT (n : Nat) (G : List (List Int)) (D_num D_den : Int)
    (v : List Int) (e : KKTEntry) : Bool :=
  let ⟨bs, cs⟩ := e
  Nat.beq bs.length cs.length &&
  allRowsLen n bs &&
  allIntNonneg cs &&
  let u := vecMatIntAccum cs bs (listZero n)
  let h := kktQuadSum G bs cs
  let Δ := listDot v (matVecInt G u) - h
  zLt 0 Δ && zLe (D_num * quadInt G u) (D_den * Δ * Δ)

mutual
@[expose] def checkFPTreeGo (n : Nat) (G B : List (List Int))
    (d_ints : List Int) (U_ints : List (List Int))
    (W_int D_num D_den : Int) (kkts : CertTree KKTEntry)
    (k : Nat) (acc : Int) (yTail : List Int) : FPTree → Bool
  | .zero => Nat.beq k 0 && intListAllZero yTail
  | .leaf certIdx neg =>
    Nat.beq k 0 &&
    match certGet? kkts certIdx with
    | none => false
    | some e =>
      let v0 := vecMatInt yTail B
      let v := if neg then listNeg v0 else v0
      checkKKT n G D_num D_den v e
  | .prune => false
  | .branch lo hi children =>
    match k with
    | 0 => false
    | k' + 1 =>
      let rem := W_int - acc
      let row := rowListGet U_ints k'
      let mk := listGetInt row k'
      let dk := listGetInt d_ints k'
      let shift := listDot (listDropInt (k' + 1) row) yTail
      let tLo := mk * (lo - 1) + shift
      let tHi := mk * (hi + 1) + shift
      zLt 0 rem &&
      zLt 0 mk &&
      zLt 0 dk &&
      zLe lo (hi + 1) &&
      zLe tLo 0 && zLe rem (dk * tLo * tLo) &&
      zLe 0 tHi && zLe rem (dk * tHi * tHi) &&
      checkFPTreeChildren n G B d_ints U_ints W_int D_num D_den kkts
        k' acc yTail hi mk dk shift rem lo children

@[expose] def checkFPTreeChildren (n : Nat) (G B : List (List Int))
    (d_ints : List Int) (U_ints : List (List Int))
    (W_int D_num D_den : Int) (kkts : CertTree KKTEntry)
    (k' : Nat) (acc : Int) (yTail : List Int)
    (hi mk dk shift rem cur : Int) : List (Int × FPTree) → Bool
  | [] => zLt hi cur
  | (x, ch) :: rest =>
    zLe cur hi &&
    zEq x cur &&
    (let t := mk * x + shift
     let cost := dk * t * t
     match ch with
     | .prune => zLe rem cost
     | _ =>
       zLt cost rem &&
       checkFPTreeGo n G B d_ints U_ints W_int D_num D_den kkts
         k' (acc + cost) (x :: yTail) ch) &&
    checkFPTreeChildren n G B d_ints U_ints W_int D_num D_den kkts
      k' acc yTail hi mk dk shift rem (cur + 1) rest
end

@[expose] def checkFPTree (n : Nat) (G B : List (List Int))
    (d_ints : List Int) (U_ints : List (List Int))
    (W_int D_num D_den : Int) (kkts : CertTree KKTEntry) (tree : FPTree) : Bool :=
  Nat.blt 0 n &&
  Nat.beq B.length n &&
  allRowsLen n B &&
  Nat.beq d_ints.length n &&
  allIntPos d_ints &&
  Nat.beq U_ints.length n &&
  allRowsLen n U_ints &&
  checkFPTreeGo n G B d_ints U_ints W_int D_num D_den kkts n 0 [] tree

/-! ### Checker Soundness Lemmas -/

private lemma zEq_iff {a b : Int} : zEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [zEq]

private lemma zLe_iff {a b : Int} : zLe a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [zLe] <;> omega

private lemma zLt_iff {a b : Int} : zLt a b = true ↔ a < b := by
  cases a <;> cases b <;> simp [zLt] <;> omega

private lemma natAll_iff {k : Nat} {f : Nat → Bool} :
    natAll k f = true ↔ ∀ i, i < k → f i = true := by
  induction k with
  | zero => simp [natAll]
  | succ k ih =>
    simp only [natAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, fk⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hk i hlt
      · exact fk
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

private lemma listGetInt_eq_getD (l : List Int) (i : Nat) :
    listGetInt l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => cases i <;> simp [listGetInt]
  | cons x xs ih =>
    cases i with
    | zero => simp [listGetInt]
    | succ k => simp [listGetInt, ih]

private lemma rowListGet_eq_getD (l : List (List Int)) (i : Nat) :
    rowListGet l i = l.getD i [] := by
  induction l generalizing i with
  | nil => cases i <;> simp [rowListGet]
  | cons x xs ih =>
    cases i with
    | zero => simp [rowListGet]
    | succ k => simp [rowListGet, ih]

private lemma listDropInt_length (k : Nat) (l : List Int) :
    (listDropInt k l).length = l.length - k := by
  induction k generalizing l with
  | zero => simp [listDropInt]
  | succ k ih =>
    cases l with
    | nil => simp [listDropInt]
    | cons x xs => simp [listDropInt, ih]

private lemma listGetInt_listDropInt (k i : Nat) (l : List Int) :
    listGetInt (listDropInt k l) i = listGetInt l (k + i) := by
  induction k generalizing l with
  | zero => simp [listDropInt]
  | succ k ih =>
    cases l with
    | nil => simp [listDropInt, listGetInt]
    | cons x xs =>
      rw [show k + 1 + i = (k + i) + 1 by omega]
      simp [listDropInt, listGetInt, ih]

private lemma listZero_length (n : Nat) : (listZero n).length = n := by
  induction n with
  | zero => simp [listZero]
  | succ n ih => simp [listZero, ih]

private lemma listGetInt_listZero (n i : Nat) : listGetInt (listZero n) i = 0 := by
  induction n generalizing i with
  | zero => simp [listZero, listGetInt]
  | succ n ih =>
    cases i with
    | zero => simp [listZero, listGetInt]
    | succ k => simp [listZero, listGetInt, ih]

private lemma listNeg_length (l : List Int) : (listNeg l).length = l.length := by
  induction l with
  | nil => simp [listNeg]
  | cons x xs ih => simp [listNeg, ih]

private lemma listGetInt_listNeg (l : List Int) (i : Nat) :
    listGetInt (listNeg l) i = -listGetInt l i := by
  induction l generalizing i with
  | nil => simp [listNeg, listGetInt]
  | cons x xs ih =>
    cases i with
    | zero => simp [listNeg, listGetInt]
    | succ k => simp [listNeg, listGetInt, ih]

private lemma listScale_length (c : Int) (l : List Int) : (listScale c l).length = l.length := by
  induction l with
  | nil => simp [listScale]
  | cons x xs ih => simp [listScale, ih]

private lemma listGetInt_listScale (c : Int) (l : List Int) (i : Nat) :
    listGetInt (listScale c l) i = c * listGetInt l i := by
  induction l generalizing i with
  | nil => simp [listScale, listGetInt]
  | cons x xs ih =>
    cases i with
    | zero => simp [listScale, listGetInt]
    | succ k => simp [listScale, listGetInt, ih]

private lemma listAdd_length (a b : List Int) (h : a.length = b.length) :
    (listAdd a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [listAdd] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [listAdd, ih ys h]

private lemma listGetInt_listAdd (a b : List Int) (h : a.length = b.length) (i : Nat) :
    listGetInt (listAdd a b) i = listGetInt a i + listGetInt b i := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => simp [listAdd, listGetInt]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases i with
      | zero => simp [listAdd, listGetInt]
      | succ k => simp [listAdd, listGetInt, ih ys h k]

private lemma listDot_eq_sum (n : Nat) (a b : List Int) (ha : a.length = n) (hb : b.length = n) :
    listDot a b = ∑ i : Fin n, listGetInt a i.1 * listGetInt b i.1 := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp [listDot] at ha hb ⊢
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        rw [Fin.sum_univ_succ]
        simp [listDot, listGetInt, ih xs ys ha hb]

private lemma matVecInt_length (M : List (List Int)) (v : List Int) :
    (matVecInt M v).length = M.length := by
  induction M with
  | nil => simp [matVecInt]
  | cons r rs ih => simp [matVecInt, ih]

private lemma listGetInt_matVecInt (M : List (List Int)) (v : List Int) (i : Nat) :
    listGetInt (matVecInt M v) i = listDot (rowListGet M i) v := by
  induction M generalizing i with
  | nil => cases i <;> simp [matVecInt, rowListGet, listGetInt, listDot]
  | cons r rs ih =>
    cases i with
    | zero => simp [matVecInt, rowListGet, listGetInt]
    | succ k => simp [matVecInt, rowListGet, listGetInt, ih k]

private lemma quadInt_eq_sum {n : Nat} (G_list : List (List Int)) (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G_list.length = n ∧
      ∀ i : Fin n, (G_list.getD i.1 []).length = n ∧
        ∀ j : Fin n, listGetInt (G_list.getD i.1 []) j.1 = G i j)
    (v : List Int) (hv : v.length = n) :
    quadInt G_list v = ∑ i : Fin n, ∑ j : Fin n, listGetInt v i.1 * G i j * listGetInt v j.1 := by
  rw [quadInt, listDot_eq_sum n v (matVecInt G_list v) hv (by rw [matVecInt_length, hG.1])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [listGetInt_matVecInt, rowListGet_eq_getD]
  have hrow := (hG.2 i).1
  have hcol := (hG.2 i).2
  rw [listDot_eq_sum n _ v hrow hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcol j]
  ring

private lemma intListEq_eq {a b : List Int} (h : intListEq a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp [intListEq] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [intListEq] at h
    | cons y ys =>
      simp only [intListEq, Bool.and_eq_true, zEq_iff] at h
      rw [h.1, ih h.2]

private lemma intListAllZero_spec {l : List Int} (h : intListAllZero l = true) (i : Nat) :
    listGetInt l i = 0 := by
  induction l generalizing i with
  | nil => simp [listGetInt]
  | cons x xs ih =>
    simp only [intListAllZero, Bool.and_eq_true, zEq_iff] at h
    cases i with
    | zero => simp [listGetInt, h.1]
    | succ k => simp [listGetInt, ih h.2 k]

private lemma natListMem_spec {x : Nat} {l : List Nat} (h : natListMem x l = true) :
    ∃ i, i < l.length ∧ natListGet l i = x := by
  induction l with
  | nil => simp [natListMem] at h
  | cons y ys ih =>
    simp only [natListMem, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | hmem
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨i, hi, heq⟩ := ih hmem
      exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

private lemma natFlipParity_div_two (x : Nat) : natFlipParity x / 2 = x / 2 := by
  unfold natFlipParity
  split
  · next h =>
    have hmod : x % 2 = 1 := Nat.beq_eq.mp h
    omega
  · next h =>
    have hne : x % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    omega

private lemma natFlipParity_invol (x : Nat) : natFlipParity (natFlipParity x) = x := by
  unfold natFlipParity
  split
  · next h =>
    have hmod : x % 2 = 1 := Nat.beq_eq.mp h
    have h1 : Nat.beq ((x - 1) % 2) 1 = false := by
      cases hb : Nat.beq ((x - 1) % 2) 1
      · rfl
      · exfalso; have := Nat.beq_eq.mp hb; omega
    simp [h1]
    omega
  · next h =>
    have hne : x % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    have h1 : Nat.beq ((x + 1) % 2) 1 = true := Nat.beq_eq.mpr (by omega)
    simp [h1]

private lemma natFlipParity_mod_two (x : Nat) :
    Nat.beq (natFlipParity x % 2) 1 = !(Nat.beq (x % 2) 1) := by
  unfold natFlipParity
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · have hb : Nat.beq (x % 2) 1 = false := by simp [h0]; decide
    have hb2 : Nat.beq ((x + 1) % 2) 1 = true := Nat.beq_eq.mpr (by omega)
    simp [hb, hb2]
  · have hb : Nat.beq (x % 2) 1 = true := Nat.beq_eq.mpr h1
    have hb2 : Nat.beq ((x - 1) % 2) 1 = false := by
      cases hc : Nat.beq ((x - 1) % 2) 1
      · rfl
      · exfalso; have := Nat.beq_eq.mp hc; omega
    simp [hb, hb2]

private lemma natFlipParity_lt {x m : Nat} (hx : x < 2 * m) : natFlipParity x < 2 * m := by
  unfold natFlipParity
  split
  · next h =>
    have hmod : x % 2 = 1 := Nat.beq_eq.mp h
    omega
  · next h =>
    have hne : x % 2 ≠ 1 := fun h1 => h (Nat.beq_eq.mpr h1)
    omega

private lemma allRowsLen_iff {n : Nat} {bs : List (List Int)} :
    allRowsLen n bs = true ↔ ∀ b ∈ bs, b.length = n := by
  induction bs with
  | nil => simp [allRowsLen]
  | cons b bs ih =>
    simp only [allRowsLen, Bool.and_eq_true, Nat.beq_eq, List.mem_cons, ih]
    constructor
    · rintro ⟨hb, hbs⟩ x (rfl | hx)
      · exact hb
      · exact hbs x hx
    · intro h
      exact ⟨h b (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

private lemma allRowsLen_rowListGet {n : Nat} {bs : List (List Int)}
    (h : allRowsLen n bs = true) (i : Nat) (hi : i < bs.length) :
    (rowListGet bs i).length = n := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    simp only [allRowsLen, Bool.and_eq_true, Nat.beq_eq] at h
    cases i with
    | zero => simp [rowListGet, h.1]
    | succ k => exact ih h.2 k (Nat.lt_of_succ_lt_succ hi)

private lemma allIntNonneg_listGetInt {cs : List Int} (h : allIntNonneg cs = true) (i : Nat) :
    0 ≤ listGetInt cs i := by
  induction cs generalizing i with
  | nil => simp [listGetInt]
  | cons c cs ih =>
    simp only [allIntNonneg, Bool.and_eq_true, zLe_iff] at h
    cases i with
    | zero => simp [listGetInt, h.1]
    | succ k => simp [listGetInt, ih h.2 k]

private lemma allIntPos_listGetInt {ds : List Int} (h : allIntPos ds = true)
    (i : Nat) (hi : i < ds.length) : 0 < listGetInt ds i := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    simp only [allIntPos, Bool.and_eq_true, zLt_iff] at h
    cases i with
    | zero => simp [listGetInt, h.1]
    | succ k => exact ih h.2 k (Nat.lt_of_succ_lt_succ hi)

private lemma vecMatInt_spec {m n : Nat} (hm : 0 < m)
    (y : List Int) (B : List (List Int))
    (hy : y.length = m) (hB : B.length = m) (hBrows : allRowsLen n B = true) :
    (vecMatInt y B).length = n ∧
      ∀ j : Fin n, listGetInt (vecMatInt y B) j.1 =
        ∑ i : Fin m, listGetInt y i.1 * listGetInt (rowListGet B i.1) j.1 := by
  induction m generalizing y B with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      cases y with
      | nil => simp at hy
      | cons y0 ys =>
        cases ys with
        | cons _ _ => simp at hy
        | nil =>
          cases B with
          | nil => simp at hB
          | cons b0 bs =>
            cases bs with
            | cons _ _ => simp at hB
            | nil =>
              have hb0 : b0.length = n := allRowsLen_rowListGet hBrows 0 (by simp)
              constructor
              · simpa [vecMatInt, listScale_length] using hb0
              · intro j
                simp [vecMatInt, listGetInt_listScale, listGetInt, rowListGet]
    | succ m' =>
      cases y with
      | nil => simp at hy
      | cons y0 ys =>
        cases B with
        | nil => simp at hB
        | cons b0 bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hy hB
          simp only [allRowsLen, Bool.and_eq_true, Nat.beq_eq] at hBrows
          have hrest := ih (Nat.succ_pos m') ys bs hy hB hBrows.2
          have hvec : vecMatInt (y0 :: ys) (b0 :: bs) =
              listAdd (listScale y0 b0) (vecMatInt ys bs) := by
            cases ys with
            | nil => simp at hy
            | cons _ _ =>
              cases bs with
              | nil => simp at hB
              | cons _ _ => rfl
          rw [hvec]
          have hlen_eq : (listScale y0 b0).length = (vecMatInt ys bs).length := by
            rw [listScale_length, hBrows.1, hrest.1]
          constructor
          · rw [listAdd_length _ _ hlen_eq, listScale_length, hBrows.1]
          · intro j
            rw [listGetInt_listAdd _ _ hlen_eq, listGetInt_listScale, hrest.2 j]
            conv_rhs => rw [Fin.sum_univ_succ]
            simp [listGetInt, rowListGet]

private lemma vecMatIntAccum_spec {n : Nat}
    (cs : List Int) (bs : List (List Int)) (acc : List Int)
    (hacc : acc.length = n) (hlen : cs.length = bs.length) (hrows : allRowsLen n bs = true) :
    (vecMatIntAccum cs bs acc).length = n ∧
      ∀ j : Fin n, listGetInt (vecMatIntAccum cs bs acc) j.1 =
        listGetInt acc j.1 + ∑ i : Fin cs.length, listGetInt cs i.1 * listGetInt (rowListGet bs i.1) j.1 := by
  induction cs generalizing bs acc with
  | nil =>
    cases bs with
    | nil => simp [vecMatIntAccum, hacc]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [allRowsLen, Bool.and_eq_true, Nat.beq_eq] at hrows
      have hlen_eq : acc.length = (listScale c b).length := by
        rw [hacc, listScale_length, hrows.1]
      have hnext_len : (listAdd acc (listScale c b)).length = n := by
        rw [listAdd_length _ _ hlen_eq, hacc]
      have ih' := ih bs (listAdd acc (listScale c b)) hnext_len hlen hrows.2
      refine ⟨ih'.1, fun j => ?_⟩
      simp only [vecMatIntAccum]
      rw [ih'.2 j, listGetInt_listAdd _ _ hlen_eq, listGetInt_listScale]
      simp only [List.length_cons]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp [listGetInt, rowListGet]
      ring

private lemma kktQuadSum_spec (G : List (List Int)) (bs : List (List Int)) (cs : List Int)
    (hlen : bs.length = cs.length) :
    kktQuadSum G bs cs = ∑ i : Fin cs.length, listGetInt cs i.1 * quadInt G (rowListGet bs i.1) := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [kktQuadSum]
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [kktQuadSum]
      simp only [List.length_cons]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [ih cs hlen]
      simp [listGetInt, rowListGet]

private lemma zVec_mem_lattice {n : ℕ}
    (Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (z : Fin n → ℤ) :
    Φ (fun i => (z i : ℝ)) ∈
      AddSubgroup.map Φ.toAddMonoidHom
        (Submodule.span ℤ (Set.range (Pi.single · (1 : ℝ)))).toAddSubgroup := by
  refine ⟨fun i => (z i : ℝ), ?_, rfl⟩
  have hvec : (fun i : Fin n => (z i : ℝ)) = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (z i) (Submodule.subset_span ⟨i, rfl⟩)

private lemma div_two_lt {a m : Nat} (h : a < 2 * m) : a / 2 < m := by omega

private lemma checkFacets_checkVerts_diam_le {n : ℕ} (_ : 0 < n)
    (G : Matrix (Fin n) (Fin n) ℤ) (G_list : List (List Int))
    (hG_list : G_list.length = n ∧
      ∀ i : Fin n, (G_list.getD i.1 []).length = n ∧
        ∀ j : Fin n, listGetInt (G_list.getD i.1 []) j.1 = G i j)
    (hG_symm : ∀ i j, G i j = G j i)
    (Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : ℝ) (hS : 0 < S)
    (hΦ : ∀ x y : Fin n → ℝ, inner ℝ (Φ x) (Φ y) = (∑ i, ∑ j, x i * (G i j : ℝ) * y j) / S)
    (m K : ℕ) (R_num R_den : ℤ) (hRn : 0 < R_num) (hRd : 0 < R_den)
    (facets : CertTree FacetEntry) (verts : CertTree VertEntry)
    (hFacets : checkFacets n m G_list facets = true)
    (hVerts : checkVerts n m K G_list R_num R_den facets verts = true) :
    let Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
      AddSubgroup.map Φ.toAddMonoidHom
        (Submodule.span ℤ (Set.range (Pi.single · (1 : ℝ)))).toAddSubgroup
    Metric.diam (voronoiCell Λ) ≤ 2 * Real.sqrt ((R_num : ℝ) / ((R_den : ℝ) * S)) := by
  intro Λ
  have hΛ : IsFullLattice n Λ := by
    let e := Pi.basisFun ℝ (Fin n)
    let bΛ := e.map Φ
    refine ⟨bΛ, ?_⟩
    ext x
    simp only [Λ, SetLike.mem_coe, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨y, hy, rfl⟩
      show Φ y ∈ Submodule.span ℤ (Set.range bΛ)
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, by simp [bΛ, e, Pi.basisFun_apply]⟩
      | zero => simp
      | add _ _ _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
      | smul k _ _ ha => simpa only [map_zsmul] using Submodule.smul_mem _ k ha
    · intro hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        exact ⟨Pi.single i (1 : ℝ), Submodule.subset_span ⟨i, rfl⟩, by simp [bΛ, e]⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero Φ⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        exact ⟨u + v, Submodule.add_mem _ hu hv, map_add Φ u v⟩
      | smul k _ _ ha =>
        rcases ha with ⟨u, hu, rfl⟩
        exact ⟨k • u, Submodule.smul_mem _ k hu, map_zsmul Φ k u⟩
  simp only [checkFacets, Bool.and_eq_true, Nat.beq_eq, natAll_iff] at hFacets
  obtain ⟨⟨_, _⟩, hFac_i⟩ := hFacets
  simp only [checkVerts, Bool.and_eq_true, Nat.blt_eq, natAll_iff] at hVerts
  obtain ⟨⟨hK_pos, hm_pos⟩, hVert_k⟩ := hVerts
  have hF_isSome : ∀ i : Fin m, (certGet? facets i.1).isSome := fun i => by
    have hi := hFac_i i.1 i.2
    cases hget : certGet? facets i.1 with
    | none => simp [hget] at hi
    | some _ => rfl
  let fEntry (i : Fin m) : FacetEntry := (certGet? facets i.1).get (hF_isSome i)
  have hF_get : ∀ i : Fin m, certGet? facets i.1 = some (fEntry i) := fun i =>
    (Option.some_get (hF_isSome i)).symm
  have hF_spec : ∀ i : Fin m,
      (fEntry i).b.length = n ∧ (fEntry i).a.length = n ∧
      (fEntry i).a = matVecInt G_list (fEntry i).b ∧
      (fEntry i).r = listDot (fEntry i).b (fEntry i).a := fun i => by
    have hi := hFac_i i.1 i.2
    rw [hF_get i] at hi
    simp only [Bool.and_eq_true, Nat.beq_eq, zEq_iff] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, intListEq_eq hi.1.2, hi.2⟩
  have hV_isSome : ∀ k : Fin K, (certGet? verts k.1).isSome := fun k => by
    have hk := hVert_k k.1 k.2
    cases hget : certGet? verts k.1 with
    | none => simp [hget] at hk
    | some _ => rfl
  let vEntry (k : Fin K) : VertEntry := (certGet? verts k.1).get (hV_isSome k)
  have hV_get : ∀ k : Fin K, certGet? verts k.1 = some (vEntry k) := fun k =>
    (Option.some_get (hV_isSome k)).symm
  have hV_spec : ∀ k : Fin K,
      (vEntry k).p.length = n ∧ 0 < (vEntry k).q ∧
      (vEntry k).acts.length = n ∧ (vEntry k).nbrs.length = n ∧
      R_den * quadInt G_list (vEntry k).p ≤ R_num * (vEntry k).q * (vEntry k).q ∧
      ∀ j : Fin n,
        let fi := natListGet (vEntry k).acts j.1
        let w := natListGet (vEntry k).nbrs j.1
        fi < 2 * m ∧ w < 2 * K ∧
        ∀ (hfi : fi < 2 * m) (hw : w < 2 * K),
          let f := fEntry ⟨fi / 2, div_two_lt hfi⟩
          let nv := vEntry ⟨w / 2, div_two_lt hw⟩
          let fodd := Nat.beq (fi % 2) 1
          let wodd := Nat.beq (w % 2) 1
          let dp := listDot f.a (vEntry k).p
          let sdp := if fodd = true then -dp else dp
          let dw := listDot f.a nv.p
          let flip := match fodd, wodd with
            | true, false => true
            | false, true => true
            | _, _ => false
          let sdw := if flip = true then -dw else dw
          2 * sdp = f.r * (vEntry k).q ∧
          2 * sdw < f.r * nv.q ∧
          ∀ t : Fin n, t ≠ j →
            let ft := natListGet (vEntry k).acts t.1
            let req := if wodd = true then natFlipParity ft else ft
            natListMem req nv.acts = true := fun k => by
    have hk := hVert_k k.1 k.2
    rw [hV_get k] at hk
    simp only [Bool.and_eq_true, zLt_iff, zLe_iff, natAll_iff] at hk
    rcases hk with ⟨⟨⟨⟨⟨hvp, hq⟩, hacts⟩, hnbrs⟩, hquad⟩, hj_all⟩
    rw [Nat.beq_eq] at hvp hacts hnbrs
    refine ⟨hvp, hq, hacts, hnbrs, hquad, fun j => ?_⟩
    have hj := hj_all j.1 j.2
    dsimp only at hj ⊢
    set fi := natListGet (vEntry k).acts j.1
    set w := natListGet (vEntry k).nbrs j.1
    simp only [Nat.blt_eq] at hj
    obtain ⟨⟨hfi_lt, hw_lt⟩, hmatch⟩ := hj
    refine ⟨hfi_lt, hw_lt, fun hfi hw => ?_⟩
    have hfi_div : fi / 2 < m := div_two_lt hfi
    have hw_div : w / 2 < K := div_two_lt hw
    rw [hF_get ⟨fi / 2, hfi_div⟩, hV_get ⟨w / 2, hw_div⟩] at hmatch
    simp only [Bool.and_eq_true, zEq_iff, zLt_iff, natAll_iff] at hmatch
    refine ⟨hmatch.1.1, hmatch.1.2, fun t htj => ?_⟩
    have ht := hmatch.2 t.1 t.2
    have hbeq : Nat.beq t.1 j.1 = false := by
      cases hb : Nat.beq t.1 j.1
      · rfl
      · exact absurd (Fin.ext (Nat.beq_eq.mp hb)) htj
    rw [hbeq] at ht
    exact ht
  let facetVec (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
    Φ (fun c => (listGetInt (fEntry i).b c.1 : ℝ))
  have hfacetVec_mem : ∀ i : Fin m, facetVec i ∈ Λ := fun i =>
    zVec_mem_lattice Φ (fun c => listGetInt (fEntry i).b c.1)
  have hfacetVec_normSq : ∀ i : Fin m,
      ‖facetVec i‖ ^ 2 = ((fEntry i).r : ℝ) / S := fun i => by
    obtain ⟨hb_len, _, ha_eq, hr_eq⟩ := hF_spec i
    rw [← real_inner_self_eq_norm_sq, hΦ]
    congr 1
    have hquad : (fEntry i).r =
        ∑ c : Fin n, ∑ d : Fin n, listGetInt (fEntry i).b c.1 * G c d * listGetInt (fEntry i).b d.1 := by
      rw [hr_eq, ha_eq, ← quadInt_eq_sum G_list G hG_list _ hb_len, quadInt]
    exact_mod_cast hquad.symm
  let halfA : Fin (2 * m) → EuclideanSpace ℝ (Fin n) := fun fi =>
    let i : Fin m := ⟨fi.1 / 2, div_two_lt fi.2⟩
    if Nat.beq (fi.1 % 2) 1 = true then -facetVec i else facetVec i
  let halfB : Fin (2 * m) → ℝ := fun fi =>
    let i : Fin m := ⟨fi.1 / 2, div_two_lt fi.2⟩
    ((fEntry i).r : ℝ) / (2 * S)
  have hhalfA_mem : ∀ fi : Fin (2 * m), halfA fi ∈ Λ := fun fi => by
    dsimp [halfA]
    split
    · exact Λ.neg_mem (hfacetVec_mem _)
    · exact hfacetVec_mem _
  have hhalfA_normSq : ∀ fi : Fin (2 * m),
      ‖halfA fi‖ ^ 2 = ((fEntry ⟨fi.1 / 2, div_two_lt fi.2⟩).r : ℝ) / S := fun fi => by
    dsimp [halfA]
    split
    · rw [norm_neg, hfacetVec_normSq]
    · exact hfacetVec_normSq _
  have hhalfA_flip : ∀ x (hx : x < 2 * m),
      halfA ⟨natFlipParity x, natFlipParity_lt hx⟩ = -halfA ⟨x, hx⟩ := fun x hx => by
    dsimp [halfA]
    have hdiv : natFlipParity x / 2 = x / 2 := natFlipParity_div_two x
    have hmod : Nat.beq (natFlipParity x % 2) 1 = !(Nat.beq (x % 2) 1) := natFlipParity_mod_two x
    simp only [hmod]
    cases Nat.beq (x % 2) 1 <;> simp [hdiv]
  have hhalfB_flip : ∀ x (hx : x < 2 * m),
      halfB ⟨natFlipParity x, natFlipParity_lt hx⟩ = halfB ⟨x, hx⟩ := fun x hx => by
    simp only [halfB, natFlipParity_div_two]
  let vertVec (k : Fin K) : EuclideanSpace ℝ (Fin n) :=
    Φ (fun c => (listGetInt (vEntry k).p c.1 : ℝ) / ((vEntry k).q : ℝ))
  let V : Fin (2 * K) → EuclideanSpace ℝ (Fin n) := fun w =>
    let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
    if Nat.beq (w.1 % 2) 1 = true then -vertVec k else vertVec k
  have hV_flip : ∀ x (hx : x < 2 * K),
      V ⟨natFlipParity x, natFlipParity_lt hx⟩ = -V ⟨x, hx⟩ := fun x hx => by
    dsimp [V]
    have hdiv : natFlipParity x / 2 = x / 2 := natFlipParity_div_two x
    have hmod : Nat.beq (natFlipParity x % 2) 1 = !(Nat.beq (x % 2) 1) := natFlipParity_mod_two x
    simp only [hmod]
    cases Nat.beq (x % 2) 1 <;> simp [hdiv]
  have hInner_fv : ∀ (i : Fin m) (k : Fin K),
      inner ℝ (facetVec i) (vertVec k) =
        (listDot (fEntry i).a (vEntry k).p : ℝ) / (((vEntry k).q : ℝ) * S) := fun i k => by
    obtain ⟨hb_len, ha_len, ha_eq, _⟩ := hF_spec i
    obtain ⟨vp_len, hq_pos, _⟩ := hV_spec k
    have hq_ne : ((vEntry k).q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hq_pos)
    rw [hΦ]
    have hdot_int : listDot (fEntry i).a (vEntry k).p =
        ∑ c : Fin n, ∑ d : Fin n,
          listGetInt (fEntry i).b c.1 * G c d * listGetInt (vEntry k).p d.1 := by
      rw [listDot_eq_sum n _ _ ha_len vp_len]
      have hsum_d : ∀ d : Fin n, listGetInt (fEntry i).a d.1 =
          ∑ c : Fin n, listGetInt (fEntry i).b c.1 * G c d := fun d => by
        rw [ha_eq, listGetInt_matVecInt, rowListGet_eq_getD]
        rw [listDot_eq_sum n _ _ (hG_list.2 d).1 hb_len]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [(hG_list.2 d).2 c, hG_symm d c]
        ring
      simp_rw [hsum_d, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hdot_real : (listDot (fEntry i).a (vEntry k).p : ℝ) =
        ∑ c : Fin n, ∑ d : Fin n,
          (listGetInt (fEntry i).b c.1 : ℝ) * (G c d : ℝ) * (listGetInt (vEntry k).p d.1 : ℝ) := by
      exact_mod_cast hdot_int
    have hpull : (∑ c : Fin n, ∑ d : Fin n,
          (listGetInt (fEntry i).b c.1 : ℝ) * (G c d : ℝ) *
            ((listGetInt (vEntry k).p d.1 : ℝ) / ((vEntry k).q : ℝ))) =
        (∑ c : Fin n, ∑ d : Fin n,
          (listGetInt (fEntry i).b c.1 : ℝ) * (G c d : ℝ) * (listGetInt (vEntry k).p d.1 : ℝ)) /
          ((vEntry k).q : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [hpull, ← hdot_real]
    field_simp [hq_ne, hS.ne']
  have hInner_half : ∀ (fi : Fin (2 * m)) (w : Fin (2 * K)),
      let i : Fin m := ⟨fi.1 / 2, div_two_lt fi.2⟩
      let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
      let fodd := Nat.beq (fi.1 % 2) 1
      let wodd := Nat.beq (w.1 % 2) 1
      let dw := listDot (fEntry i).a (vEntry k).p
      let flip := match fodd, wodd with | true, false => true | false, true => true | _, _ => false
      let sdw := if flip then -dw else dw
      inner ℝ (halfA fi) (V w) = (sdw : ℝ) / (((vEntry k).q : ℝ) * S) := fun fi w => by
    dsimp only [halfA, V]
    cases hf : Nat.beq (fi.1 % 2) 1 <;> cases hw : Nat.beq (w.1 % 2) 1
    · simp [hInner_fv]
    · simp [inner_neg_right, hInner_fv, neg_div]
    · simp [inner_neg_left, hInner_fv, neg_div]
    · simp [inner_neg_left, inner_neg_right, hInner_fv]
  let act : Fin (2 * K) → Fin n → Fin (2 * m) := fun w j =>
    let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
    let fi := natListGet (vEntry k).acts j.1
    have hfi : fi < 2 * m := (hV_spec k).2.2.2.2.2 j |>.1
    if Nat.beq (w.1 % 2) 1 = true then ⟨natFlipParity fi, natFlipParity_lt hfi⟩ else ⟨fi, hfi⟩
  let nbr : Fin (2 * K) → Fin n → Fin (2 * K) := fun w j =>
    let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
    let nb := natListGet (vEntry k).nbrs j.1
    have hnb : nb < 2 * K := (hV_spec k).2.2.2.2.2 j |>.2.1
    if Nat.beq (w.1 % 2) 1 = true then ⟨natFlipParity nb, natFlipParity_lt hnb⟩ else ⟨nb, hnb⟩
  let R : ℝ := Real.sqrt ((R_num : ℝ) / ((R_den : ℝ) * S))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hNorm : ∀ w : Fin (2 * K), ‖V w‖ ≤ R := fun w => by
    let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
    obtain ⟨vp_len, hq_pos, _, _, hle_int, _⟩ := hV_spec k
    have hV_sq : ‖V w‖ ^ 2 = (quadInt G_list (vEntry k).p : ℝ) / (((vEntry k).q : ℝ) ^ 2 * S) := by
      have hnorm : ‖V w‖ = ‖vertVec k‖ := by
        dsimp [V]
        split
        · exact norm_neg _
        · rfl
      rw [hnorm, ← real_inner_self_eq_norm_sq, hΦ]
      have hquad : quadInt G_list (vEntry k).p =
          ∑ c : Fin n, ∑ d : Fin n,
            listGetInt (vEntry k).p c.1 * G c d * listGetInt (vEntry k).p d.1 :=
        quadInt_eq_sum G_list G hG_list _ vp_len
      have hquad_real : (quadInt G_list (vEntry k).p : ℝ) =
          ∑ c : Fin n, ∑ d : Fin n,
            (listGetInt (vEntry k).p c.1 : ℝ) * (G c d : ℝ) * (listGetInt (vEntry k).p d.1 : ℝ) := by
        exact_mod_cast hquad
      have hpull : (∑ c : Fin n, ∑ d : Fin n,
            ((listGetInt (vEntry k).p c.1 : ℝ) / ((vEntry k).q : ℝ)) * (G c d : ℝ) *
              ((listGetInt (vEntry k).p d.1 : ℝ) / ((vEntry k).q : ℝ))) =
          (∑ c : Fin n, ∑ d : Fin n,
            (listGetInt (vEntry k).p c.1 : ℝ) * (G c d : ℝ) * (listGetInt (vEntry k).p d.1 : ℝ)) /
            ((vEntry k).q : ℝ) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      rw [hpull, ← hquad_real, div_div]
    have hRd_pos : (0 : ℝ) < (R_den : ℝ) := Int.cast_pos.mpr hRd
    have hq_rpos : (0 : ℝ) < ((vEntry k).q : ℝ) := Int.cast_pos.mpr hq_pos
    have hle_real : (R_den : ℝ) * (quadInt G_list (vEntry k).p : ℝ) ≤
        (R_num : ℝ) * ((vEntry k).q : ℝ) * ((vEntry k).q : ℝ) := by
      exact_mod_cast hle_int
    have hsq_le : ‖V w‖ ^ 2 ≤ R ^ 2 := by
      rw [hV_sq, Real.sq_sqrt (by positivity)]
      have hden_pos : 0 < (R_den : ℝ) * ((vEntry k).q : ℝ) ^ 2 * S := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_of_sq_le_sq hsq_le hR_nonneg
  have hAct_even : ∀ (k : Fin K) (j : Fin n),
      let w : Fin (2 * K) := ⟨2 * k.1, by omega⟩
      inner ℝ (halfA (act w j)) (V w) = halfB (act w j) := fun k j => by
    dsimp only
    have hmod_w : Nat.beq ((2 * k.1) % 2) 1 = false := by
      cases hb : Nat.beq ((2 * k.1) % 2) 1
      · rfl
      · exfalso; have := Nat.beq_eq.mp hb; omega
    have hdiv_w : (2 * k.1) / 2 = k.1 := by omega
    obtain ⟨_, hq_pos, _, _, _, hj⟩ := hV_spec k
    obtain ⟨hfi, hw, hrest⟩ := hj j
    obtain ⟨hsdp, _, _⟩ := hrest hfi hw
    let fi := natListGet (vEntry k).acts j.1
    have hact_eq : act ⟨2 * k.1, by omega⟩ j = ⟨fi, hfi⟩ := by
      simp [act, hdiv_w, fi]
    rw [hact_eq]
    have hinner := hInner_half ⟨fi, hfi⟩ ⟨2 * k.1, by omega⟩
    simp only [hmod_w, hdiv_w] at hinner
    have hflip_simp : (match Nat.beq (fi % 2) 1, false with
        | true, false => true | false, true => true | _, _ => false) = Nat.beq (fi % 2) 1 := by
      cases Nat.beq (fi % 2) 1 <;> rfl
    rw [hflip_simp] at hinner
    rw [hinner]
    dsimp [halfB]
    have hq_ne : ((vEntry k).q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hq_pos)
    have hsdp_real : 2 * (if Nat.beq (fi % 2) 1 = true then -((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a (vEntry k).p : ℤ) : ℝ)
        else ((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a (vEntry k).p : ℤ) : ℝ)) =
        ((fEntry ⟨fi / 2, div_two_lt hfi⟩).r : ℝ) * ((vEntry k).q : ℝ) := by
      have hcast : ((if Nat.beq (fi % 2) 1 = true then -listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a (vEntry k).p
          else listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a (vEntry k).p : ℤ) : ℝ) =
          if Nat.beq (fi % 2) 1 = true then -((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a (vEntry k).p : ℤ) : ℝ)
          else ((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a (vEntry k).p : ℤ) : ℝ) := by
        cases Nat.beq (fi % 2) 1 <;> simp
      rw [← hcast]
      exact_mod_cast hsdp
    cases hb : Nat.beq (fi % 2) 1 <;> simp only [hb] at hinner hsdp_real ⊢ <;> field_simp [hq_ne, hS.ne'] <;> linarith
  have hAct : ∀ w : Fin (2 * K), ∀ j : Fin n, inner ℝ (halfA (act w j)) (V w) = halfB (act w j) := by
    intro w j
    let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
    rcases Nat.mod_two_eq_zero_or_one w.1 with h0 | h1
    · have hw_eq : w = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hw_eq]
      exact hAct_even k j
    · have hwe : (2 * k.1) % 2 = 0 := by omega
      let fi := natListGet (vEntry k).acts j.1
      have hfi : fi < 2 * m := (hV_spec k).2.2.2.2.2 j |>.1
      have hact_odd : act w j = ⟨natFlipParity fi, natFlipParity_lt hfi⟩ := by
        simp [act, h1, k, fi]
      have hact_even : act ⟨2 * k.1, by omega⟩ j = ⟨fi, hfi⟩ := by
        simp [act, hwe, show (2 * k.1) / 2 = k.1 by omega, fi]
      have hV_odd : V w = -V ⟨2 * k.1, by omega⟩ := by
        have h1' : V w = -vertVec k := by simp [V, h1, k]
        have h2' : V ⟨2 * k.1, by omega⟩ = vertVec k := by
          simp [V, hwe, show (2 * k.1) / 2 = k.1 by omega]
        rw [h1', h2']
      rw [hact_odd, hhalfA_flip fi hfi, hV_odd, inner_neg_left, inner_neg_right, neg_neg,
        hhalfB_flip fi hfi, ← hact_even]
      exact hAct_even k j
  have hNbrLt_even : ∀ (k : Fin K) (j : Fin n),
      let w : Fin (2 * K) := ⟨2 * k.1, by omega⟩
      inner ℝ (halfA (act w j)) (V (nbr w j)) < halfB (act w j) := fun k j => by
    dsimp only
    have hmod_w : Nat.beq ((2 * k.1) % 2) 1 = false := by
      cases hb : Nat.beq ((2 * k.1) % 2) 1
      · rfl
      · exfalso; have := Nat.beq_eq.mp hb; omega
    have hdiv_w : (2 * k.1) / 2 = k.1 := by omega
    obtain ⟨_, _, _, _, _, hj⟩ := hV_spec k
    obtain ⟨hfi, hnb, hrest⟩ := hj j
    obtain ⟨_, hsdw, _⟩ := hrest hfi hnb
    let fi := natListGet (vEntry k).acts j.1
    let nb := natListGet (vEntry k).nbrs j.1
    have hact_eq : act ⟨2 * k.1, by omega⟩ j = ⟨fi, hfi⟩ := by simp [act, hdiv_w, fi]
    have hnbr_eq : nbr ⟨2 * k.1, by omega⟩ j = ⟨nb, hnb⟩ := by simp [nbr, hdiv_w, nb]
    rw [hact_eq, hnbr_eq]
    have hinner := hInner_half ⟨fi, hfi⟩ ⟨nb, hnb⟩
    rw [hinner]
    dsimp [halfB]
    let nv := vEntry ⟨nb / 2, div_two_lt hnb⟩
    have hnvq_pos : 0 < nv.q := (hV_spec ⟨nb / 2, div_two_lt hnb⟩).2.1
    have hnvq_rpos : (0 : ℝ) < (nv.q : ℝ) := Int.cast_pos.mpr hnvq_pos
    let fl := match Nat.beq (fi % 2) 1, Nat.beq (nb % 2) 1 with
      | true, false => true | false, true => true | _, _ => false
    have hcast : ((if fl = true then -listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p
        else listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p : ℤ) : ℝ) =
        if fl = true then -((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p : ℤ) : ℝ)
        else ((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p : ℤ) : ℝ) := by
      cases fl <;> simp
    have hsdw_real : (2 : ℝ) * (if fl = true then -((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p : ℤ) : ℝ)
        else ((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p : ℤ) : ℝ)) <
        ((fEntry ⟨fi / 2, div_two_lt hfi⟩).r : ℝ) * (nv.q : ℝ) := by
      rw [← hcast]
      exact_mod_cast hsdw
    rw [div_lt_div_iff₀ (mul_pos hnvq_rpos hS) (mul_pos two_pos hS)]
    change (if fl = true then -((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p : ℤ) : ℝ)
      else ((listDot (fEntry ⟨fi / 2, div_two_lt hfi⟩).a nv.p : ℤ) : ℝ)) * (2 * S) <
      ((fEntry ⟨fi / 2, div_two_lt hfi⟩).r : ℝ) * ((nv.q : ℝ) * S)
    nlinarith
  have hNbrLt : ∀ w : Fin (2 * K), ∀ j : Fin n,
      inner ℝ (halfA (act w j)) (V (nbr w j)) < halfB (act w j) := by
    intro w j
    let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
    rcases Nat.mod_two_eq_zero_or_one w.1 with h0 | h1
    · have hw_eq : w = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hw_eq]
      exact hNbrLt_even k j
    · have hwe : (2 * k.1) % 2 = 0 := by omega
      let fi := natListGet (vEntry k).acts j.1
      have hfi : fi < 2 * m := (hV_spec k).2.2.2.2.2 j |>.1
      let nb := natListGet (vEntry k).nbrs j.1
      have hnb : nb < 2 * K := (hV_spec k).2.2.2.2.2 j |>.2.1
      have hact_odd : act w j = ⟨natFlipParity fi, natFlipParity_lt hfi⟩ := by
        simp [act, h1, k, fi]
      have hnbr_odd : nbr w j = ⟨natFlipParity nb, natFlipParity_lt hnb⟩ := by
        simp [nbr, h1, k, nb]
      have hact_even : act ⟨2 * k.1, by omega⟩ j = ⟨fi, hfi⟩ := by
        simp [act, hwe, show (2 * k.1) / 2 = k.1 by omega, fi]
      have hnbr_even : nbr ⟨2 * k.1, by omega⟩ j = ⟨nb, hnb⟩ := by
        simp [nbr, hwe, show (2 * k.1) / 2 = k.1 by omega, nb]
      rw [hact_odd, hnbr_odd, hhalfA_flip fi hfi, hV_flip nb hnb, inner_neg_left,
        inner_neg_right, neg_neg, hhalfB_flip fi hfi, ← hact_even, ← hnbr_even]
      exact hNbrLt_even k j
  have hNbrEq_even : ∀ (k : Fin K) (j t : Fin n), j ≠ t →
      let w : Fin (2 * K) := ⟨2 * k.1, by omega⟩
      inner ℝ (halfA (act w j)) (V (nbr w t)) = halfB (act w j) := fun k j t hjt => by
    dsimp only
    have hmod_w : Nat.beq ((2 * k.1) % 2) 1 = false := by
      cases hb : Nat.beq ((2 * k.1) % 2) 1
      · rfl
      · exfalso; have := Nat.beq_eq.mp hb; omega
    have hdiv_w : (2 * k.1) / 2 = k.1 := by omega
    obtain ⟨_, _, _, _, _, ht_spec⟩ := hV_spec k
    obtain ⟨hfi_t, hnb_t, hrest_t⟩ := ht_spec t
    obtain ⟨_, _, ht_mem⟩ := hrest_t hfi_t hnb_t
    have hmem := ht_mem j hjt
    let nb := natListGet (vEntry k).nbrs t.1
    let fi := natListGet (vEntry k).acts j.1
    have hfi : fi < 2 * m := (hV_spec k).2.2.2.2.2 j |>.1
    have hact_eq : act ⟨2 * k.1, by omega⟩ j = ⟨fi, hfi⟩ := by simp [act, hdiv_w, fi]
    have hnbr_eq : nbr ⟨2 * k.1, by omega⟩ t = ⟨nb, hnb_t⟩ := by simp [nbr, hdiv_w, nb]
    rw [hact_eq, hnbr_eq]
    let k' : Fin K := ⟨nb / 2, div_two_lt hnb_t⟩
    have hk'_acts_len : (vEntry k').acts.length = n := (hV_spec k').2.2.1
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := natListMem_spec hmem
    have hidx_lt_k' : idx < (vEntry k').acts.length := hidx_lt
    let idxFin : Fin n := ⟨idx, by omega⟩
    have hact_k' := hAct ⟨2 * k'.1, by omega⟩ idxFin
    have hmod_k' : (2 * k'.1) % 2 = 0 := by omega
    have hdiv_k' : (2 * k'.1) / 2 = k'.1 := by omega
    have hfi' : natListGet (vEntry k').acts idxFin.1 < 2 * m :=
      (hV_spec k').2.2.2.2.2 idxFin |>.1
    have hact_k'_eq : act ⟨2 * k'.1, by omega⟩ idxFin =
        ⟨natListGet (vEntry k').acts idxFin.1, hfi'⟩ := by
      simp [act, hmod_k', hdiv_k']
    rw [hact_k'_eq] at hact_k'
    have hreq_eq : natListGet (vEntry k').acts idxFin.1 =
        (if Nat.beq (nb % 2) 1 = true then natFlipParity fi else fi) := hidx_eq
    rcases Nat.mod_two_eq_zero_or_one nb with hnb0 | hnb1
    · have hV_nb : V ⟨nb, hnb_t⟩ = V ⟨2 * k'.1, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp [k']; omega)
      have hfi_eq : (⟨natListGet (vEntry k').acts idxFin.1, hfi'⟩ : Fin (2 * m)) = ⟨fi, hfi⟩ := by
        apply Fin.ext
        simpa [hnb0] using hreq_eq
      rw [hV_nb, ← hfi_eq]
      exact hact_k'
    · have hV_nb : V ⟨nb, hnb_t⟩ = -V ⟨2 * k'.1, by omega⟩ := by
        have h1' : V ⟨nb, hnb_t⟩ = -vertVec k' := by simp [V, hnb1, k']
        have h2' : V ⟨2 * k'.1, by omega⟩ = vertVec k' := by simp [V, hmod_k', hdiv_k']
        rw [h1', h2']
      have hfi_eq : (⟨natListGet (vEntry k').acts idxFin.1, hfi'⟩ : Fin (2 * m)) =
          ⟨natFlipParity fi, natFlipParity_lt hfi⟩ := by
        apply Fin.ext
        simpa [hnb1] using hreq_eq
      rw [hfi_eq, hhalfA_flip fi hfi, hhalfB_flip fi hfi, inner_neg_left] at hact_k'
      rw [hV_nb, inner_neg_right]
      exact hact_k'
  have hNbrEq : ∀ w : Fin (2 * K), ∀ j t : Fin n, j ≠ t →
      inner ℝ (halfA (act w j)) (V (nbr w t)) = halfB (act w j) := by
    intro w j t hjt
    let k : Fin K := ⟨w.1 / 2, div_two_lt w.2⟩
    rcases Nat.mod_two_eq_zero_or_one w.1 with h0 | h1
    · have hw_eq : w = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hw_eq]
      exact hNbrEq_even k j t hjt
    · have hwe : (2 * k.1) % 2 = 0 := by omega
      let fi := natListGet (vEntry k).acts j.1
      have hfi : fi < 2 * m := (hV_spec k).2.2.2.2.2 j |>.1
      let nb := natListGet (vEntry k).nbrs t.1
      have hnb : nb < 2 * K := (hV_spec k).2.2.2.2.2 t |>.2.1
      have hact_odd : act w j = ⟨natFlipParity fi, natFlipParity_lt hfi⟩ := by
        simp [act, h1, k, fi]
      have hnbr_odd : nbr w t = ⟨natFlipParity nb, natFlipParity_lt hnb⟩ := by
        simp [nbr, h1, k, nb]
      have hact_even : act ⟨2 * k.1, by omega⟩ j = ⟨fi, hfi⟩ := by
        simp [act, hwe, show (2 * k.1) / 2 = k.1 by omega, fi]
      have hnbr_even : nbr ⟨2 * k.1, by omega⟩ t = ⟨nb, hnb⟩ := by
        simp [nbr, hwe, show (2 * k.1) / 2 = k.1 by omega, nb]
      rw [hact_odd, hnbr_odd, hhalfA_flip fi hfi, hV_flip nb hnb, inner_neg_left,
        inner_neg_right, neg_neg, hhalfB_flip fi hfi, ← hact_even, ← hnbr_even]
      exact hNbrEq_even k j t hjt
  have hBall : ∀ x ∈ voronoiCell Λ, ‖x‖ ≤ R := fun x hx => by
    have hx_half : ∀ fi : Fin (2 * m), inner ℝ (halfA fi) x ≤ halfB fi := fun fi => by
      have hx_in := (voronoiCell_mem_iff_inner.mp hx) (halfA fi) (hhalfA_mem fi)
      rw [real_inner_comm] at hx_in
      rw [hhalfA_normSq] at hx_in
      have h2B : ((fEntry ⟨fi.1 / 2, div_two_lt fi.2⟩).r : ℝ) / S = 2 * halfB fi := by
        dsimp [halfB]; ring
      rw [h2B] at hx_in
      linarith
    exact polytope_norm_le_of_one_skeleton_closure halfA halfB (Nat.mul_pos (by decide) hK_pos)
      V act nbr hR_nonneg hNorm hAct hNbrEq hNbrLt hx_half
  have hcov_le : coveringRadius Λ ≤ R := coveringRadius_le_of_forall hΛ hR_nonneg hBall
  rw [diam_voronoiCell_eq_two_mul_coveringRadius hΛ]
  exact mul_le_mul_of_nonneg_left hcov_le zero_le_two

private lemma checkKKT_sound {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ) (G_list : List (List Int))
    (hG_list : G_list.length = n ∧
      ∀ i : Fin n, (G_list.getD i.1 []).length = n ∧
        ∀ j : Fin n, listGetInt (G_list.getD i.1 []) j.1 = G i j)
    (Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : ℝ) (hS : 0 < S)
    (hΦ : ∀ x y : Fin n → ℝ, inner ℝ (Φ x) (Φ y) = (∑ i, ∑ j, x i * (G i j : ℝ) * y j) / S)
    (D_num D_den : ℤ) (_ : 0 < D_num) (hDd : 0 < D_den)
    (v : List Int) (hv_len : v.length = n) (e : KKTEntry)
    (hKKT : checkKKT n G_list D_num D_den v e = true) :
    let Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
      AddSubgroup.map Φ.toAddMonoidHom
        (Submodule.span ℤ (Set.range (Pi.single · (1 : ℝ)))).toAddSubgroup
    (D_num : ℝ) / ((D_den : ℝ) * S) ≤
      cellDist Λ (Φ (fun i => (listGetInt v i.1 : ℝ))) ^ 2 := by
  intro Λ
  rcases e with ⟨bs, cs⟩
  simp only [checkKKT, Bool.and_eq_true, Nat.beq_eq, zLt_iff, zLe_iff] at hKKT
  rcases hKKT with ⟨⟨⟨hbs_len, hrows⟩, hcs_nn⟩, ⟨hΔ_pos, hcs_ineq⟩⟩
  set u := vecMatIntAccum cs bs (listZero n)
  set h := kktQuadSum G_list bs cs
  set Δ := listDot v (matVecInt G_list u) - h
  have hu_spec := vecMatIntAccum_spec cs bs (listZero n) (listZero_length n) hbs_len.symm hrows
  have hu_len : u.length = n := hu_spec.1
  let r := cs.length
  let b_vecs : Fin r → EuclideanSpace ℝ (Fin n) := fun j =>
    Φ (fun i => (listGetInt (rowListGet bs j.1) i.1 : ℝ))
  have hb_mem : ∀ j : Fin r, b_vecs j ∈ Λ := fun j =>
    zVec_mem_lattice Φ (fun i => listGetInt (rowListGet bs j.1) i.1)
  let c_reals : Fin r → ℝ := fun j => (listGetInt cs j.1 : ℝ)
  have hc_nn : ∀ j : Fin r, 0 ≤ c_reals j := fun j => by
    dsimp [c_reals]
    exact_mod_cast allIntNonneg_listGetInt hcs_nn j.1
  let u_vec : EuclideanSpace ℝ (Fin n) := Φ (fun i => (listGetInt u i.1 : ℝ))
  have hu_vec_eq : u_vec = ∑ j : Fin r, c_reals j • b_vecs j := by
    apply Φ.symm.injective
    simp only [u_vec, LinearEquiv.symm_apply_apply, map_sum, map_smul, b_vecs]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c_reals]
    have hi := hu_spec.2 i
    rw [listGetInt_listZero, zero_add] at hi
    exact_mod_cast hi
  have hh_eq : (h : ℝ) / S = ∑ j : Fin r, c_reals j * ‖b_vecs j‖ ^ 2 := by
    have hsum : h = ∑ j : Fin r, listGetInt cs j.1 * quadInt G_list (rowListGet bs j.1) :=
      kktQuadSum_spec G_list bs cs hbs_len
    have hsum_r : (h : ℝ) / S =
        ∑ j : Fin r, c_reals j * ((quadInt G_list (rowListGet bs j.1) : ℝ) / S) := by
      have hcast : (h : ℝ) = ∑ j : Fin r, c_reals j * (quadInt G_list (rowListGet bs j.1) : ℝ) := by
        dsimp [c_reals]
        exact_mod_cast hsum
      rw [hcast, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum_r]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hb_len : (rowListGet bs j.1).length = n := allRowsLen_rowListGet hrows j.1 (by omega)
    rw [← real_inner_self_eq_norm_sq, hΦ]
    congr 1
    exact_mod_cast quadInt_eq_sum G_list G hG_list _ hb_len
  let v_vec : EuclideanSpace ℝ (Fin n) := Φ (fun i => (listGetInt v i.1 : ℝ))
  have hv_inner : inner ℝ v_vec u_vec = (listDot v (matVecInt G_list u) : ℝ) / S := by
    rw [hΦ]
    congr 1
    have hdot_int : listDot v (matVecInt G_list u) =
        ∑ i : Fin n, ∑ j : Fin n, listGetInt v i.1 * G i j * listGetInt u j.1 := by
      rw [listDot_eq_sum n v (matVecInt G_list u) hv_len (by rw [matVecInt_length, hG_list.1])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [listGetInt_matVecInt, rowListGet_eq_getD,
        listDot_eq_sum n _ u (hG_list.2 i).1 hu_len, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hG_list.2 i).2 j]
      ring
    exact_mod_cast hdot_int.symm
  have hΔ_eq : (Δ : ℝ) / S = inner ℝ v_vec (∑ j, c_reals j • b_vecs j) - ∑ j, c_reals j * ‖b_vecs j‖ ^ 2 := by
    rw [← hu_vec_eq, hv_inner, ← hh_eq]
    dsimp [Δ]
    push_cast
    ring
  have hΔ_rpos : 0 < (Δ : ℝ) / S := div_pos (Int.cast_pos.mpr hΔ_pos) hS
  have hcs_bound := cellDist_sq_mul_ge_of_supporting_vec Λ v_vec b_vecs hb_mem c_reals hc_nn
    (by rw [← hΔ_eq]; exact hΔ_rpos.le)
  rw [← hΔ_eq, ← hu_vec_eq] at hcs_bound
  have hu_norm_sq : ‖u_vec‖ ^ 2 = (quadInt G_list u : ℝ) / S := by
    rw [← real_inner_self_eq_norm_sq, hΦ]
    congr 1
    exact_mod_cast (quadInt_eq_sum G_list G hG_list u hu_len).symm
  have hu_pos : 0 < ‖u_vec‖ ^ 2 := by
    by_contra hu0
    have hle0 : ‖u_vec‖ ^ 2 ≤ 0 := le_of_not_gt hu0
    have heq0 : ‖u_vec‖ = 0 := by nlinarith [sq_nonneg ‖u_vec‖]
    have hu_zero : u_vec = 0 := norm_eq_zero.mp heq0
    have hh_nn : 0 ≤ ∑ j : Fin r, c_reals j * ‖b_vecs j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc_nn j) (sq_nonneg _)
    have h1 : (Δ : ℝ) / S ≤ 0 := by
      rw [hΔ_eq, ← hu_vec_eq, hu_zero, inner_zero_right, zero_sub]
      linarith
    linarith
  have hDd_pos : (0 : ℝ) < (D_den : ℝ) := Int.cast_pos.mpr hDd
  have hineq_real : (D_num : ℝ) * (quadInt G_list u : ℝ) ≤ (D_den : ℝ) * (Δ : ℝ) ^ 2 := by
    rw [mul_assoc] at hcs_ineq
    have : (D_num : ℝ) * (quadInt G_list u : ℝ) ≤ (D_den : ℝ) * ((Δ : ℝ) * (Δ : ℝ)) := by
      exact_mod_cast hcs_ineq
    linarith [sq (Δ : ℝ)]
  have hstep : ((D_num : ℝ) / ((D_den : ℝ) * S)) * ‖u_vec‖ ^ 2 ≤ ((Δ : ℝ) / S) ^ 2 := by
    rw [hu_norm_sq]
    have hden_pos : 0 < (D_den : ℝ) * S ^ 2 := by positivity
    calc ((D_num : ℝ) / ((D_den : ℝ) * S)) * ((quadInt G_list u : ℝ) / S)
        = ((D_num : ℝ) * (quadInt G_list u : ℝ)) / ((D_den : ℝ) * S ^ 2) := by ring
      _ ≤ ((D_den : ℝ) * (Δ : ℝ) ^ 2) / ((D_den : ℝ) * S ^ 2) :=
          div_le_div_of_nonneg_right hineq_real hden_pos.le
      _ = ((Δ : ℝ) / S) ^ 2 := by field_simp [hDd_pos.ne', hS.ne']
  have hmul_le : ((D_num : ℝ) / ((D_den : ℝ) * S)) * ‖u_vec‖ ^ 2 ≤
      cellDist Λ v_vec ^ 2 * ‖u_vec‖ ^ 2 := le_trans hstep hcs_bound
  exact le_of_mul_le_mul_right hmul_le hu_pos

private lemma sum_fin_tail {n : ℕ} (k : ℕ) (hk : k ≤ n) (g : Fin n → ℤ)
    (hg : ∀ j : Fin n, j.1 < k → g j = 0) :
    ∑ j : Fin n, g j = ∑ i : Fin (n - k), g ⟨k + i.1, by omega⟩ := by
  induction k with
  | zero =>
    have heq : n - 0 = n := Nat.sub_zero n
    refine Fintype.sum_equiv (finCongr heq.symm) _ _ fun j => ?_
    simp
  | succ k' ih =>
    have hk' : k' ≤ n := Nat.le_of_succ_le hk
    have ih' := ih hk' (fun j hj => hg j (Nat.lt_succ_of_lt hj))
    rw [ih']
    have hsub : n - k' = (n - (k' + 1)) + 1 := by omega
    rw [Fintype.sum_equiv (finCongr hsub) _
        (fun i : Fin ((n - (k' + 1)) + 1) => g ⟨k' + i.1, by omega⟩)
        (fun i => by simp)]
    rw [Fin.sum_univ_succ]
    have hzero : g ⟨k' + (0 : Fin ((n - (k' + 1)) + 1)).1, by omega⟩ = 0 :=
      hg ⟨k', by omega⟩ (Nat.lt_succ_self k')
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext
    simp only [Fin.val_succ]
    omega

private lemma fp_branch_bounds {x lo hi mk shift dk t cost rem : ℤ}
    (hmk : 0 < mk) (hdk : 0 < dk) (ht : t = mk * x + shift) (hcost : cost = dk * t * t)
    (hcost_lt : cost < rem)
    (htLo_le : mk * (lo - 1) + shift ≤ 0)
    (htLo_rem : rem ≤ dk * (mk * (lo - 1) + shift) * (mk * (lo - 1) + shift))
    (htHi_ge : 0 ≤ mk * (hi + 1) + shift)
    (htHi_rem : rem ≤ dk * (mk * (hi + 1) + shift) * (mk * (hi + 1) + shift)) :
    lo ≤ x ∧ x ≤ hi := by
  constructor
  · by_contra hlt
    have hle : x ≤ lo - 1 := by omega
    have ht_le : t ≤ mk * (lo - 1) + shift := by subst ht; nlinarith
    have hsq_le : (mk * (lo - 1) + shift) * (mk * (lo - 1) + shift) ≤ t * t := by nlinarith
    have hcost_ge : rem ≤ cost := by subst hcost; nlinarith
    omega
  · by_contra hlt
    have hge : hi + 1 ≤ x := by omega
    have ht_ge : mk * (hi + 1) + shift ≤ t := by subst ht; nlinarith
    have hsq_le : (mk * (hi + 1) + shift) * (mk * (hi + 1) + shift) ≤ t * t := by nlinarith
    have hcost_ge : rem ≤ cost := by subst hcost; nlinarith
    omega

private lemma checkFPTreeChildren_mem {n : ℕ} {G B : List (List Int)}
    {d_ints : List Int} {U_ints : List (List Int)}
    {W_int D_num D_den : Int} {kkts : CertTree KKTEntry}
    {k' : Nat} {acc : Int} {yTail : List Int}
    {hi mk dk shift rem cur : Int} {children : List (Int × FPTree)}
    (h : checkFPTreeChildren n G B d_ints U_ints W_int D_num D_den kkts
      k' acc yTail hi mk dk shift rem cur children = true)
    {x : Int} (hx_lo : cur ≤ x) (hx_hi : x ≤ hi) :
    ∃ ch : FPTree,
      let t := mk * x + shift
      let cost := dk * t * t
      match ch with
      | .prune => rem ≤ cost
      | _ => cost < rem ∧
          checkFPTreeGo n G B d_ints U_ints W_int D_num D_den kkts
            k' (acc + cost) (x :: yTail) ch = true := by
  induction children generalizing cur with
  | nil =>
    simp only [checkFPTreeChildren, zLt_iff] at h
    omega
  | cons hd rest ih =>
    rcases hd with ⟨x0, ch0⟩
    simp only [checkFPTreeChildren, Bool.and_eq_true, zLe_iff, zEq_iff] at h
    rcases h with ⟨⟨⟨_, hx0⟩, hch0⟩, hrest⟩
    rw [hx0] at hch0
    rcases eq_or_lt_of_le hx_lo with rfl | hlt
    · refine ⟨ch0, ?_⟩
      cases ch0 with
      | prune => simpa [zLe_iff] using hch0
      | zero => simpa [Bool.and_eq_true, zLt_iff] using hch0
      | leaf _ _ => simpa [Bool.and_eq_true, zLt_iff] using hch0
      | branch _ _ _ => simpa [Bool.and_eq_true, zLt_iff] using hch0
    · exact ih hrest (by omega)

private lemma checkFPTree_sound {n : ℕ} (hn : 0 < n)
    (G B : Matrix (Fin n) (Fin n) ℤ) (G_list B_list : List (List Int))
    (hG_list : G_list.length = n ∧
      ∀ i : Fin n, (G_list.getD i.1 []).length = n ∧
        ∀ j : Fin n, listGetInt (G_list.getD i.1 []) j.1 = G i j)
    (hB_list : B_list.length = n ∧
      ∀ i : Fin n, (B_list.getD i.1 []).length = n ∧
        ∀ j : Fin n, listGetInt (B_list.getD i.1 []) j.1 = B i j)
    (Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : ℝ) (hS : 0 < S)
    (hΦ : ∀ x y : Fin n → ℝ, inner ℝ (Φ x) (Φ y) = (∑ i, ∑ j, x i * (G i j : ℝ) * y j) / S)
    (Q_chol_sub : ℤ) (d_sub : List Int) (U_sub : List (List Int))
    (hUsub_tri : ∀ i j : Fin n, j < i → listGetInt (U_sub.getD i.1 []) j.1 = 0)
    (hUsub_len : ∀ k : Fin n, (U_sub.getD k.1 []).length = n)
    (D_num D_den W_scaled : ℤ) (hDn : 0 < D_num) (hDd : 0 < D_den)
    (kkts : CertTree KKTEntry) (fpTree : FPTree)
    (hFP : checkFPTree n G_list B_list d_sub U_sub (Q_chol_sub * W_scaled) D_num D_den kkts fpTree = true) :
    let Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
      AddSubgroup.map Φ.toAddMonoidHom
        (Submodule.span ℤ (Set.range (Pi.single · (1 : ℝ)))).toAddSubgroup
    ∀ y : Fin n → ℤ, y ≠ 0 →
      (∑ p : Fin n, listGetInt d_sub p.1 *
        (∑ j : Fin n, listGetInt (U_sub.getD p.1 []) j.1 * y j) ^ 2 < Q_chol_sub * W_scaled) →
      (D_num : ℝ) / ((D_den : ℝ) * S) ≤
        cellDist Λ (Φ (fun j => ∑ i : Fin n, (y i : ℝ) * (B i j : ℝ))) ^ 2 := by
  intro Λ y hy0 hW
  simp only [checkFPTree, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hFP
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hB_len⟩, hB_rows⟩, hd_len⟩, hd_pos⟩, hU_len⟩, hU_rows⟩, hGo_root⟩ := hFP
  let W_int := Q_chol_sub * W_scaled
  let term : Fin n → ℤ := fun p =>
    listGetInt d_sub p.1 * (∑ j : Fin n, listGetInt (U_sub.getD p.1 []) j.1 * y j) ^ 2
  have hterm_nonneg : ∀ p : Fin n, 0 ≤ term p := fun p => by
    have hdp : 0 < listGetInt d_sub p.1 := allIntPos_listGetInt hd_pos p.1 (by omega)
    exact mul_nonneg hdp.le (sq_nonneg _)
  let acc_of (k : ℕ) : ℤ := ∑ p : Fin n, if k ≤ p.1 then term p else 0
  have hgo_ind : ∀ k (hk : k ≤ n) (yTail : List Int) (tree : FPTree),
      yTail.length = n - k →
      (∀ i : Fin (n - k), listGetInt yTail i.1 = y ⟨k + i.1, by omega⟩) →
      checkFPTreeGo n G_list B_list d_sub U_sub W_int D_num D_den kkts
        k (acc_of k) yTail tree = true →
      (D_num : ℝ) / ((D_den : ℝ) * S) ≤
        cellDist Λ (Φ (fun j => ∑ i : Fin n, (y i : ℝ) * (B i j : ℝ))) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro hk yTail tree hy_len hy_tail hGo
      have hy_n : yTail.length = n := by simpa using hy_len
      cases tree with
      | zero =>
        simp only [checkFPTreeGo] at hGo
        exfalso
        apply hy0
        ext i
        have hi := intListAllZero_spec hGo i.1
        have hti := hy_tail ⟨i.1, by omega⟩
        simp only [Nat.zero_add, Fin.eta] at hti
        simp only [Pi.zero_apply]
        rw [← hti, hi]
      | leaf certIdx neg =>
        simp only [checkFPTreeGo] at hGo
        cases hget : certGet? kkts certIdx with
        | none => simp [hget] at hGo
        | some e =>
          simp only [hget] at hGo
          have hvec := vecMatInt_spec hn yTail B_list hy_n hB_len hB_rows
          let v0 := vecMatInt yTail B_list
          let v := if neg then listNeg v0 else v0
          have hv_len : v.length = n := by
            dsimp [v, v0]
            cases neg <;> simp [listNeg_length, hvec.1]
          have hkkt := checkKKT_sound G G_list hG_list Φ S hS hΦ D_num D_den hDn hDd v hv_len e hGo
          have hv_eq : (fun j : Fin n => (listGetInt v j.1 : ℝ)) =
              (if neg then -(fun j : Fin n => ∑ i : Fin n, (y i : ℝ) * (B i j : ℝ))
               else (fun j : Fin n => ∑ i : Fin n, (y i : ℝ) * (B i j : ℝ))) := by
            have hv0_eq : ∀ j : Fin n, listGetInt v0 j.1 = ∑ i : Fin n, y i * B i j := fun j => by
              rw [hvec.2 j]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hti := hy_tail ⟨i.1, by omega⟩
              simp only [Nat.zero_add, Fin.eta] at hti
              rw [hti, rowListGet_eq_getD, (hB_list.2 i).2 j]
            cases neg <;> ext j
            · simp [v, hv0_eq j]
            · simp [v, listGetInt_listNeg, hv0_eq j]
          rw [hv_eq] at hkkt
          cases neg
          · simpa using hkkt
          · simpa [map_neg, cellDist_neg] using hkkt
      | prune => simp [checkFPTreeGo] at hGo
      | branch _ _ _ => simp [checkFPTreeGo] at hGo
    | succ k' ih =>
      intro hk yTail tree hy_len hy_tail hGo
      cases tree with
      | zero => simp [checkFPTreeGo] at hGo
      | leaf _ _ => simp [checkFPTreeGo] at hGo
      | prune => simp [checkFPTreeGo] at hGo
      | branch lo hi children =>
        simp only [checkFPTreeGo, Bool.and_eq_true, zLt_iff, zLe_iff] at hGo
        rcases hGo with ⟨⟨⟨⟨⟨⟨⟨⟨_, hmk_pos⟩, hdk_pos⟩, _⟩, htLo_le⟩, htLo_rem⟩, htHi_ge⟩, htHi_rem⟩, hchildren⟩
        let row := rowListGet U_sub k'
        let mk := listGetInt row k'
        let dk := listGetInt d_sub k'
        let shift := listDot (listDropInt (k' + 1) row) yTail
        have hrow_eq : row = U_sub.getD k' [] := rowListGet_eq_getD U_sub k'
        have hrow_len : row.length = n := by rw [hrow_eq]; exact hUsub_len ⟨k', by omega⟩
        have hdrop_len : (listDropInt (k' + 1) row).length = n - (k' + 1) := by
          rw [listDropInt_length, hrow_len]
        have hshift_sum : shift = ∑ i : Fin (n - (k' + 1)),
            listGetInt row (k' + 1 + i.1) * y ⟨k' + 1 + i.1, by omega⟩ := by
          dsimp [shift]
          rw [listDot_eq_sum (n - (k' + 1)) _ yTail hdrop_len hy_len]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [listGetInt_listDropInt, hy_tail i]
        let x : ℤ := y ⟨k', by omega⟩
        let t : ℤ := mk * x + shift
        have ht_eq : t = ∑ j : Fin n, listGetInt (U_sub.getD k' []) j.1 * y j := by
          have hsum := sum_fin_tail k' (by omega)
            (fun j : Fin n => listGetInt (U_sub.getD k' []) j.1 * y j)
            (fun j hj => by rw [hUsub_tri ⟨k', by omega⟩ j hj, zero_mul])
          rw [hsum]
          have hsub : n - k' = (n - (k' + 1)) + 1 := by omega
          rw [Fintype.sum_equiv (finCongr hsub) _
              (fun i : Fin ((n - (k' + 1)) + 1) =>
                listGetInt (U_sub.getD k' []) (k' + i.1) * y ⟨k' + i.1, by omega⟩)
              (fun i => by simp)]
          rw [Fin.sum_univ_succ]
          have h0_eq : listGetInt (U_sub.getD k' []) (k' + (0 : Fin ((n - (k' + 1)) + 1)).1) *
              y ⟨k' + (0 : Fin ((n - (k' + 1)) + 1)).1, by omega⟩ = mk * x := by
            simp [mk, x, hrow_eq]
          rw [h0_eq]
          dsimp [t]
          rw [hshift_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrow_eq]
          have hidx : k' + 1 + i.1 = k' + (i.1 + 1) := by omega
          have hfin : (⟨k' + 1 + i.1, by omega⟩ : Fin n) = ⟨k' + (i.1 + 1), by omega⟩ := Fin.ext hidx
          simp only [hfin]
          rw [hidx]
        let cost : ℤ := dk * t * t
        have hcost_eq : cost = term ⟨k', by omega⟩ := by
          dsimp [cost, term, dk]
          rw [← ht_eq]
          ring
        have hacc_step : acc_of k' = acc_of (k' + 1) + cost := by
          dsimp [acc_of]
          rw [hcost_eq]
          have hsplit : ∀ p : Fin n,
              (if k' ≤ p.1 then term p else 0) =
                (if k' + 1 ≤ p.1 then term p else 0) +
                  if p = ⟨k', by omega⟩ then term ⟨k', by omega⟩ else 0 := fun p => by
            by_cases hp : p = ⟨k', by omega⟩
            · subst hp; simp
            · have hp1 : p.1 ≠ k' := fun h => hp (Fin.ext h)
              by_cases hle : k' ≤ p.1
              · have hle1 : k' + 1 ≤ p.1 := by omega
                simp [hle, hle1, hp]
              · have hle1 : ¬ (k' + 1 ≤ p.1) := by omega
                simp [hle, hle1, hp]
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hacc_le_zero : acc_of k' ≤ acc_of 0 := by
          dsimp [acc_of]
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : k' ≤ p.1
          · simp [hp]
          · simp [hp, hterm_nonneg p]
        have hcost_lt_rem : cost < W_int - acc_of (k' + 1) := by
          have hacc0_lt : acc_of 0 < W_int := hW
          have h1 : acc_of (k' + 1) + cost ≤ acc_of 0 := by rw [← hacc_step]; exact hacc_le_zero
          linarith
        obtain ⟨hx_lo, hx_hi⟩ := fp_branch_bounds hmk_pos hdk_pos rfl rfl hcost_lt_rem
          htLo_le htLo_rem htHi_ge htHi_rem
        obtain ⟨ch, hch⟩ := checkFPTreeChildren_mem hchildren hx_lo hx_hi
        have hy_next_len : (x :: yTail).length = n - k' := by simp [hy_len]; omega
        have hy_next_tail : ∀ i : Fin (n - k'),
            listGetInt (x :: yTail) i.1 = y ⟨k' + i.1, by omega⟩ := by
          rintro ⟨iv, hiv⟩
          cases iv with
          | zero => simp [listGetInt, x]
          | succ j =>
            simp only [listGetInt]
            have hj : j < n - (k' + 1) := by omega
            rw [hy_tail ⟨j, hj⟩]
            congr 1; ext; simp; omega
        cases ch with
        | prune =>
          exfalso
          exact not_le_of_gt hcost_lt_rem hch
        | zero =>
          obtain ⟨_, hnext⟩ := hch
          rw [← hacc_step] at hnext
          exact ih (by omega) (x :: yTail) .zero hy_next_len hy_next_tail hnext
        | leaf idx neg =>
          obtain ⟨_, hnext⟩ := hch
          rw [← hacc_step] at hnext
          exact ih (by omega) (x :: yTail) (.leaf idx neg) hy_next_len hy_next_tail hnext
        | branch lo' hi' chs' =>
          obtain ⟨_, hnext⟩ := hch
          rw [← hacc_step] at hnext
          exact ih (by omega) (x :: yTail) (.branch lo' hi' chs') hy_next_len hy_next_tail hnext
  have hacc_n : acc_of n = 0 := by
    dsimp [acc_of]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : ¬ (n ≤ p.1) := not_le_of_gt p.2
    simp [hp]
  rw [← hacc_n] at hGo_root
  exact hgo_ind n le_rfl [] fpTree (by simp) (fun i => absurd i.2 (by omega)) hGo_root

/-- Assembly soundness theorem for kernel-verified lattice-pair width certificates. -/
theorem cert_lattice_pair_width_bound {n : ℕ} (hn : 0 < n)
    (G B : Matrix (Fin n) (Fin n) ℤ)
    (G_list B_list : List (List Int))
    (hG_list : G_list.length = n ∧
      (∀ i : Fin n, (G_list.getD i.1 []).length = n) ∧
      (∀ p : Fin n × Fin n, listGetInt (G_list.getD p.1.1 []) p.2.1 = G p.1 p.2))
    (hB_list : B_list.length = n ∧
      (∀ i : Fin n, (B_list.getD i.1 []).length = n) ∧
      (∀ p : Fin n × Fin n, listGetInt (B_list.getD p.1.1 []) p.2.1 = B p.1 p.2))
    (hG_symm : ∀ p : Fin n × Fin n, G p.1 p.2 = G p.2 p.1)
    (Q_chol_G : ℤ) (hQG : 0 < Q_chol_G)
    (d_G : Fin n → ℤ) (hdG : ∀ k, 0 < d_G k)
    (U_G : Matrix (Fin n) (Fin n) ℤ)
    (hUG_tri : ∀ p : Fin n × Fin n, p.2 < p.1 → U_G p.1 p.2 = 0)
    (hUG_diag : ∀ k : Fin n, 0 < U_G k k)
    (hCholG : ∀ p : Fin n × Fin n, Q_chol_G * G p.1 p.2 = ∑ k : Fin n, d_G k * U_G k p.1 * U_G k p.2)
    (Q_chol_sub : ℤ) (hQSub : 0 < Q_chol_sub)
    (d_sub : List Int) (U_sub : List (List Int))
    (hCholSub : ∀ p : Fin n × Fin n,
      Q_chol_sub * (∑ a : Fin n, ∑ b : Fin n, B p.1 a * G a b * B p.2 b) =
        ∑ k : Fin n, listGetInt d_sub k.1 *
          listGetInt (U_sub.getD k.1 []) p.1.1 * listGetInt (U_sub.getD k.1 []) p.2.1)
    (hUsub_tri : ∀ p : Fin n × Fin n, p.2 < p.1 → listGetInt (U_sub.getD p.1.1 []) p.2.1 = 0)
    (hUsub_len : ∀ k : Fin n, (U_sub.getD k.1 []).length = n)
    (S : ℝ) (hS : 0 < S)
    (m K k : ℕ)
    (R_num R_den D_num D_den W_scaled L_num L_den : ℤ)
    (hRn : 0 < R_num) (hRd : 0 < R_den)
    (hDn : 0 < D_num) (hDd : 0 < D_den)
    (hWs : 0 < W_scaled) (hLd : 0 < L_den) (hL : L_den < L_num)
    (hB_det : B.det ≠ 0) (hB_abs : B.det.natAbs = k)
    (facets : CertTree FacetEntry) (verts : CertTree VertEntry)
    (kkts : CertTree KKTEntry) (fpTree : FPTree)
    (hFacets : checkFacets n m G_list facets = true)
    (hVerts : checkVerts n m K G_list R_num R_den facets verts = true)
    (hFP : checkFPTree n G_list B_list d_sub U_sub (Q_chol_sub * W_scaled) D_num D_den kkts fpTree = true)
    (hWindow1 : 4 * R_num * D_den + D_num * R_den < R_den * D_den * W_scaled)
    (hWindow2 : 16 * R_num * D_num * R_den * D_den <
      (R_den * D_den * W_scaled - 4 * R_num * D_den - D_num * R_den) ^ 2)
    (hMargin : 4 * R_num * D_den * L_num ^ 2 < D_num * R_den * L_den ^ 2) :
    (∃ Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)), IsFullLattice n Λ ∧ IsFullLattice n Γ ∧
      Γ ≤ Λ ∧ Γ.relIndex Λ = k ∧ (L_num : ℝ) / (L_den : ℝ) < coloringWidth Λ Γ) ∧
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ ≤ (L_num : ℝ) / (L_den : ℝ) → ChromaticIntervalLe n k ℓ) ∧
      ChromaticLe n k := by
  have _ := hWs
  have hG_list' : G_list.length = n ∧
      ∀ i : Fin n, (G_list.getD i.1 []).length = n ∧
        ∀ j : Fin n, listGetInt (G_list.getD i.1 []) j.1 = G i j :=
    ⟨hG_list.1, fun i => ⟨hG_list.2.1 i, fun j => hG_list.2.2 ⟨i, j⟩⟩⟩
  have hB_list' : B_list.length = n ∧
      ∀ i : Fin n, (B_list.getD i.1 []).length = n ∧
        ∀ j : Fin n, listGetInt (B_list.getD i.1 []) j.1 = B i j :=
    ⟨hB_list.1, fun i => ⟨hB_list.2.1 i, fun j => hB_list.2.2 ⟨i, j⟩⟩⟩
  have hG_symm' : ∀ i j, G i j = G j i := fun i j => hG_symm ⟨i, j⟩
  have hUG_tri' : ∀ i j : Fin n, j < i → U_G i j = 0 := fun i j h => hUG_tri ⟨i, j⟩ h
  have hCholG' : ∀ i j : Fin n, Q_chol_G * G i j = ∑ k : Fin n, d_G k * U_G k i * U_G k j :=
    fun i j => hCholG ⟨i, j⟩
  have hCholSub' : ∀ i j : Fin n,
      Q_chol_sub * (∑ a : Fin n, ∑ b : Fin n, B i a * G a b * B j b) =
        ∑ k : Fin n, listGetInt d_sub k.1 *
          listGetInt (U_sub.getD k.1 []) i.1 * listGetInt (U_sub.getD k.1 []) j.1 :=
    fun i j => hCholSub ⟨i, j⟩
  have hUsub_tri' : ∀ i j : Fin n, j < i → listGetInt (U_sub.getD i.1 []) j.1 = 0 :=
    fun i j h => hUsub_tri ⟨i, j⟩ h
  obtain ⟨Φ, hΦ⟩ := exists_cholesky_embedding G Q_chol_G hQG d_G hdG U_G hUG_tri' hUG_diag hCholG' S hS
  let Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
    AddSubgroup.map Φ.toAddMonoidHom (Submodule.span ℤ (Set.range (Pi.single · (1 : ℝ)))).toAddSubgroup
  let Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
    AddSubgroup.map Φ.toAddMonoidHom
      (Submodule.span ℤ (Set.range (fun i : Fin n => fun j : Fin n => (B i j : ℝ)))).toAddSubgroup
  obtain ⟨hΛ, hΓ, hle, hrel_det⟩ := relIndex_intMatrix_eq_natAbs_det Φ B hB_det
  have hrel : Γ.relIndex Λ = k := hrel_det.trans hB_abs
  let R : ℝ := Real.sqrt ((R_num : ℝ) / ((R_den : ℝ) * S))
  let D0 : ℝ := Real.sqrt ((D_num : ℝ) / ((D_den : ℝ) * S))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (Int.cast_pos.mpr hRn) (mul_pos (Int.cast_pos.mpr hRd) hS))
  have hD0_pos : 0 < D0 := Real.sqrt_pos.mpr (div_pos (Int.cast_pos.mpr hDn) (mul_pos (Int.cast_pos.mpr hDd) hS))
  have hdiam_le : Metric.diam (voronoiCell Λ) ≤ 2 * R :=
    checkFacets_checkVerts_diam_le hn G G_list hG_list' hG_symm' Φ S hS hΦ m K R_num R_den
      hRn hRd facets verts hFacets hVerts
  have hD0_le_sub : D0 ≤ sublatticeDist Λ Γ := by
    refine le_sublatticeDist_of_forall hn hΓ fun v hvΓ hv0 => ?_
    rcases hvΓ with ⟨u, hu, rfl⟩
    have hu_span : ∃ y : Fin n → ℤ, u = ∑ i : Fin n, y i • (fun j : Fin n => (B i j : ℝ)) := by
      clear hv0
      induction hu using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        rw [Finset.sum_eq_single i (fun c _ hci => by simp [hci]) (by simp)]
        simp
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨ya, rfl⟩
        rcases hb with ⟨yb, rfl⟩
        refine ⟨ya + yb, ?_⟩
        ext j
        simp [Finset.sum_add_distrib, add_smul]
      | smul c _ _ ha =>
        rcases ha with ⟨ya, rfl⟩
        refine ⟨c • ya, ?_⟩
        ext j
        simp [Finset.smul_sum, mul_assoc]
    obtain ⟨y, rfl⟩ := hu_span
    have hy0 : y ≠ 0 := by
      intro hy
      apply hv0
      simp [hy]
    have hu_apply : (∑ i : Fin n, y i • fun j : Fin n => (B i j : ℝ)) =
        fun j : Fin n => ∑ i : Fin n, (y i : ℝ) * (B i j : ℝ) := by
      ext j
      simp [Finset.sum_apply, zsmul_eq_mul]
    rw [hu_apply]
    let v_vec : EuclideanSpace ℝ (Fin n) := Φ (fun j => ∑ i : Fin n, (y i : ℝ) * (B i j : ℝ))
    change D0 ≤ cellDist Λ v_vec
    have hnorm_sq : (Q_chol_sub : ℝ) * S * ‖v_vec‖ ^ 2 =
        ∑ p : Fin n, (listGetInt d_sub p.1 : ℝ) *
          (∑ j : Fin n, (listGetInt (U_sub.getD p.1 []) j.1 : ℝ) * (y j : ℝ)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hΦ]
      have hQ_eq : (Q_chol_sub : ℝ) * S *
          ((∑ a : Fin n, ∑ b : Fin n,
            (∑ i : Fin n, (y i : ℝ) * (B i a : ℝ)) * (G a b : ℝ) *
              (∑ j : Fin n, (y j : ℝ) * (B j b : ℝ))) / S) =
          ∑ i : Fin n, ∑ j : Fin n, (y i : ℝ) *
            ((Q_chol_sub : ℝ) * (∑ a : Fin n, ∑ b : Fin n, (B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) *
            (y j : ℝ) := by
        have hS_ne : S ≠ 0 := hS.ne'
        rw [mul_assoc, mul_div_cancel₀ _ hS_ne, Finset.mul_sum]
        have h1 : ∀ a b : Fin n, (Q_chol_sub : ℝ) *
            ((∑ i : Fin n, (y i : ℝ) * (B i a : ℝ)) * (G a b : ℝ) *
              (∑ j : Fin n, (y j : ℝ) * (B j b : ℝ))) =
            ∑ i : Fin n, ∑ j : Fin n, (y i : ℝ) *
              ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ) := by
          intro a b
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hsum_ab : (∑ a : Fin n, (Q_chol_sub : ℝ) * ∑ b : Fin n,
            (∑ i : Fin n, (y i : ℝ) * (B i a : ℝ)) * (G a b : ℝ) *
              (∑ j : Fin n, (y j : ℝ) * (B j b : ℝ))) =
            ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, (y i : ℝ) *
              ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => h1 a b
        rw [hsum_ab]
        rw [Finset.sum_comm]
        have h2 : (∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n,
            (y i : ℝ) * ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ)) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              (y i : ℝ) * ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h3 : (∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n,
              (y i : ℝ) * ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ)) =
              ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
                (y i : ℝ) * ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [h3, Finset.sum_comm]
        have h_ab_swap : (∑ b : Fin n, ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (y i : ℝ) * ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ)) =
            ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n,
              (y i : ℝ) * ((Q_chol_sub : ℝ) * ((B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ))) * (y j : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [h_ab_swap, h2]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        symm
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hQ_eq]
      have hchol_r : ∀ i j : Fin n,
          (Q_chol_sub : ℝ) * (∑ a : Fin n, ∑ b : Fin n, (B i a : ℝ) * (G a b : ℝ) * (B j b : ℝ)) =
          ∑ p : Fin n, (listGetInt d_sub p.1 : ℝ) *
            (listGetInt (U_sub.getD p.1 []) i.1 : ℝ) * (listGetInt (U_sub.getD p.1 []) j.1 : ℝ) := by
        intro i j
        exact_mod_cast hCholSub' i j
      simp_rw [hchol_r]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, (y i : ℝ) *
          (∑ p : Fin n, (listGetInt d_sub p.1 : ℝ) *
            (listGetInt (U_sub.getD p.1 []) i.1 : ℝ) * (listGetInt (U_sub.getD p.1 []) j.1 : ℝ)) *
          (y j : ℝ)) =
          ∑ p : Fin n, (listGetInt d_sub p.1 : ℝ) *
            ((∑ i : Fin n, (listGetInt (U_sub.getD p.1 []) i.1 : ℝ) * (y i : ℝ)) *
              (∑ j : Fin n, (listGetInt (U_sub.getD p.1 []) j.1 : ℝ) * (y j : ℝ))) := by
        have h1 : ∀ i j : Fin n, (y i : ℝ) *
            (∑ p : Fin n, (listGetInt d_sub p.1 : ℝ) *
              (listGetInt (U_sub.getD p.1 []) i.1 : ℝ) * (listGetInt (U_sub.getD p.1 []) j.1 : ℝ)) *
            (y j : ℝ) =
            ∑ p : Fin n, (listGetInt d_sub p.1 : ℝ) *
              ((listGetInt (U_sub.getD p.1 []) i.1 : ℝ) * (y i : ℝ)) *
              ((listGetInt (U_sub.getD p.1 []) j.1 : ℝ) * (y j : ℝ)) := fun i j => by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
        simp_rw [h1]
        have h2 : ∀ i : Fin n,
            (∑ j : Fin n, ∑ p : Fin n, (listGetInt d_sub p.1 : ℝ) *
              ((listGetInt (U_sub.getD p.1 []) i.1 : ℝ) * (y i : ℝ)) *
              ((listGetInt (U_sub.getD p.1 []) j.1 : ℝ) * (y j : ℝ))) =
            ∑ p : Fin n, ∑ j : Fin n, (listGetInt d_sub p.1 : ℝ) *
              ((listGetInt (U_sub.getD p.1 []) i.1 : ℝ) * (y i : ℝ)) *
              ((listGetInt (U_sub.getD p.1 []) j.1 : ℝ) * (y j : ℝ)) := fun i => Finset.sum_comm
        simp_rw [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hswap]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sq]
    by_cases hlt : ∑ p : Fin n, listGetInt d_sub p.1 *
        (∑ j : Fin n, listGetInt (U_sub.getD p.1 []) j.1 * y j) ^ 2 < Q_chol_sub * W_scaled
    · have hcd_sq := checkFPTree_sound hn G B G_list B_list hG_list' hB_list' Φ S hS hΦ
        Q_chol_sub d_sub U_sub hUsub_tri' hUsub_len D_num D_den W_scaled hDn hDd kkts fpTree hFP
        y hy0 hlt
      have hD0_sq : D0 ^ 2 = (D_num : ℝ) / ((D_den : ℝ) * S) := Real.sq_sqrt (by positivity)
      rw [← hD0_sq] at hcd_sq
      exact le_of_sq_le_sq hcd_sq (cellDist_nonneg Λ v_vec)
    · have hge : Q_chol_sub * W_scaled ≤ ∑ p : Fin n, listGetInt d_sub p.1 *
          (∑ j : Fin n, listGetInt (U_sub.getD p.1 []) j.1 * y j) ^ 2 := le_of_not_gt hlt
      have hge_real : (Q_chol_sub : ℝ) * (W_scaled : ℝ) ≤ (Q_chol_sub : ℝ) * S * ‖v_vec‖ ^ 2 := by
        rw [hnorm_sq]
        exact_mod_cast hge
      have hQ_rpos : (0 : ℝ) < (Q_chol_sub : ℝ) := Int.cast_pos.mpr hQSub
      have hW_le_v : (W_scaled : ℝ) / S ≤ ‖v_vec‖ ^ 2 := by
        rw [div_le_iff₀ hS]
        nlinarith
      have hRd_pos : (0 : ℝ) < (R_den : ℝ) := Int.cast_pos.mpr hRd
      have hDd_pos : (0 : ℝ) < (D_den : ℝ) := Int.cast_pos.mpr hDd
      have hW1_r : 4 * (R_num : ℝ) * (D_den : ℝ) + (D_num : ℝ) * (R_den : ℝ) <
          (R_den : ℝ) * (D_den : ℝ) * (W_scaled : ℝ) := by exact_mod_cast hWindow1
      have hW2_r : 16 * (R_num : ℝ) * (D_num : ℝ) * (R_den : ℝ) * (D_den : ℝ) <
          ((R_den : ℝ) * (D_den : ℝ) * (W_scaled : ℝ) - 4 * (R_num : ℝ) * (D_den : ℝ) -
            (D_num : ℝ) * (R_den : ℝ)) ^ 2 := by exact_mod_cast hWindow2
      have hR_sq : R ^ 2 = (R_num : ℝ) / ((R_den : ℝ) * S) := Real.sq_sqrt (by positivity)
      have hD0_sq : D0 ^ 2 = (D_num : ℝ) / ((D_den : ℝ) * S) := Real.sq_sqrt (by positivity)
      have hdiff_pos : 0 < (W_scaled : ℝ) / S - 4 * R ^ 2 - D0 ^ 2 := by
        rw [hR_sq, hD0_sq]
        have hden_pos : 0 < (R_den : ℝ) * (D_den : ℝ) * S := by positivity
        rw [show (W_scaled : ℝ) / S - 4 * ((R_num : ℝ) / ((R_den : ℝ) * S)) -
            (D_num : ℝ) / ((D_den : ℝ) * S) =
            ((R_den : ℝ) * (D_den : ℝ) * (W_scaled : ℝ) - 4 * (R_num : ℝ) * (D_den : ℝ) -
              (D_num : ℝ) * (R_den : ℝ)) / ((R_den : ℝ) * (D_den : ℝ) * S) by
          field_simp [hRd_pos.ne', hDd_pos.ne', hS.ne']]
        exact div_pos (by linarith) hden_pos
      have h4RD_lt : (4 * R * D0) ^ 2 < ((W_scaled : ℝ) / S - 4 * R ^ 2 - D0 ^ 2) ^ 2 := by
        rw [show (4 * R * D0) ^ 2 = 16 * R ^ 2 * D0 ^ 2 by ring, hR_sq, hD0_sq]
        rw [show 16 * ((R_num : ℝ) / ((R_den : ℝ) * S)) * ((D_num : ℝ) / ((D_den : ℝ) * S)) =
            (16 * (R_num : ℝ) * (D_num : ℝ) * (R_den : ℝ) * (D_den : ℝ)) /
              ((R_den : ℝ) * (D_den : ℝ) * S) ^ 2 by
          field_simp [hRd_pos.ne', hDd_pos.ne', hS.ne']]
        rw [show ((W_scaled : ℝ) / S - 4 * ((R_num : ℝ) / ((R_den : ℝ) * S)) -
            (D_num : ℝ) / ((D_den : ℝ) * S)) ^ 2 =
            ((R_den : ℝ) * (D_den : ℝ) * (W_scaled : ℝ) - 4 * (R_num : ℝ) * (D_den : ℝ) -
              (D_num : ℝ) * (R_den : ℝ)) ^ 2 / ((R_den : ℝ) * (D_den : ℝ) * S) ^ 2 by
          field_simp [hRd_pos.ne', hDd_pos.ne', hS.ne']]
        exact div_lt_div_of_pos_right hW2_r (by positivity)
      have h4RD_lin : 4 * R * D0 < (W_scaled : ℝ) / S - 4 * R ^ 2 - D0 ^ 2 := by
        nlinarith [mul_pos hR_pos hD0_pos]
      have h2RD_sq : (2 * R + D0) ^ 2 < ‖v_vec‖ ^ 2 := by nlinarith
      have h2RD_lt : 2 * R + D0 < ‖v_vec‖ := by nlinarith [norm_nonneg v_vec]
      have hcd_ge : ‖v_vec‖ - Metric.diam (voronoiCell Λ) ≤ cellDist Λ v_vec :=
        norm_sub_diam_le_cellDist hΛ v_vec
      have hdiam_le' : Metric.diam (voronoiCell Λ) ≤ 2 * R := hdiam_le
      linarith
  have hL_lt_width : (L_num : ℝ) / (L_den : ℝ) < coloringWidth Λ Γ := by
    have hdiam_pos : 0 < Metric.diam (voronoiCell Λ) := diam_voronoiCell_pos hn hΛ
    have hRd_pos : (0 : ℝ) < (R_den : ℝ) := Int.cast_pos.mpr hRd
    have hDd_pos : (0 : ℝ) < (D_den : ℝ) := Int.cast_pos.mpr hDd
    have hLd_pos : (0 : ℝ) < (L_den : ℝ) := Int.cast_pos.mpr hLd
    have hLn_pos : (0 : ℝ) < (L_num : ℝ) := by
      have : (0 : ℤ) < L_num := lt_trans hLd hL
      exact Int.cast_pos.mpr this
    have hMarg_r : 4 * (R_num : ℝ) * (D_den : ℝ) * (L_num : ℝ) ^ 2 <
        (D_num : ℝ) * (R_den : ℝ) * (L_den : ℝ) ^ 2 := by exact_mod_cast hMargin
    have hR_sq : R ^ 2 = (R_num : ℝ) / ((R_den : ℝ) * S) := Real.sq_sqrt (by positivity)
    have hD0_sq : D0 ^ 2 = (D_num : ℝ) / ((D_den : ℝ) * S) := Real.sq_sqrt (by positivity)
    have hsq_lt : ((L_num : ℝ) / (L_den : ℝ) * (2 * R)) ^ 2 < D0 ^ 2 := by
      rw [show ((L_num : ℝ) / (L_den : ℝ) * (2 * R)) ^ 2 =
          4 * R ^ 2 * ((L_num : ℝ) ^ 2 / (L_den : ℝ) ^ 2) by ring, hR_sq, hD0_sq]
      have hden_pos : 0 < (R_den : ℝ) * (D_den : ℝ) * S * (L_den : ℝ) ^ 2 := by positivity
      rw [show 4 * ((R_num : ℝ) / ((R_den : ℝ) * S)) * ((L_num : ℝ) ^ 2 / (L_den : ℝ) ^ 2) =
          (4 * (R_num : ℝ) * (D_den : ℝ) * (L_num : ℝ) ^ 2) /
            ((R_den : ℝ) * (D_den : ℝ) * S * (L_den : ℝ) ^ 2) by
        field_simp [hRd_pos.ne', hDd_pos.ne', hS.ne', hLd_pos.ne']]
      rw [show (D_num : ℝ) / ((D_den : ℝ) * S) =
          ((D_num : ℝ) * (R_den : ℝ) * (L_den : ℝ) ^ 2) /
            ((R_den : ℝ) * (D_den : ℝ) * S * (L_den : ℝ) ^ 2) by
        field_simp [hRd_pos.ne', hDd_pos.ne', hS.ne', hLd_pos.ne']]
      exact div_lt_div_of_pos_right hMarg_r hden_pos
    have hlin_lt : (L_num : ℝ) / (L_den : ℝ) * (2 * R) < D0 := by
      nlinarith [div_pos hLn_pos hLd_pos, hR_pos, hD0_pos]
    have hmul_lt : (L_num : ℝ) / (L_den : ℝ) * Metric.diam (voronoiCell Λ) < sublatticeDist Λ Γ := by
      have h1 : (L_num : ℝ) / (L_den : ℝ) * Metric.diam (voronoiCell Λ) ≤
          (L_num : ℝ) / (L_den : ℝ) * (2 * R) :=
        mul_le_mul_of_nonneg_left hdiam_le (div_nonneg hLn_pos.le hLd_pos.le)
      linarith
    exact (lt_div_iff₀ hdiam_pos).mpr hmul_lt
  have h1_lt_L : (1 : ℝ) < (L_num : ℝ) / (L_den : ℝ) := by
    have hLd_pos : (0 : ℝ) < (L_den : ℝ) := Int.cast_pos.mpr hLd
    have hL_r : (L_den : ℝ) < (L_num : ℝ) := by exact_mod_cast hL
    exact (one_lt_div hLd_pos).mpr hL_r
  have hd_gt : 1 < coloringWidth Λ Γ := lt_trans h1_lt_L hL_lt_width
  obtain ⟨hIntv, hChrom⟩ := prop_width_criterion_proof hn Λ Γ hΛ hΓ hle hd_gt
  refine ⟨⟨Λ, Γ, hΛ, hΓ, hle, hrel, hL_lt_width⟩, ?_, ?_⟩
  · intro ℓ h1ℓ hℓL
    rw [← hrel]
    exact hIntv ℓ h1ℓ (lt_of_le_of_lt hℓL hL_lt_width)
  · rwa [← hrel]

end UpperBoundsChromaticNumbers
