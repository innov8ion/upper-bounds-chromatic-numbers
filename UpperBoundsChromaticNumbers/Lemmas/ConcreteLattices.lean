module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import UpperBoundsChromaticNumbers.Lemmas.Eisenstein
public import Mathlib

public section

/-!
# Concrete Eisenstein Lattices (`D₄`, `E₆*`, `E₈`) and `E₈` Index Floor

Constructs the explicit Eisenstein isometries for `D₄`, `E₆*`, and `E₈`, proves
`ρ = √2` directly in Lean for each, and proves Corollary 4.5 for these three lattices,
Theorem 5.4 for sublattices of width at least `1` (conditionally on Blichfeldt's theorem
`γ₈ ≤ 2`, taken as a hypothesis), and
the non-vacuity sanity check `main_result_hypotheses_satisfiable_proof`.
-/

namespace UpperBoundsChromaticNumbers

/-! ### Shared Matrix, Basis, Norm, and Covering Radius Helpers -/

private noncomputable def matrixLinearEquiv {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (Matrix.mulVec M x.ofLp)
  invFun y := WithLp.toLp 2 (Matrix.mulVec N y.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  left_inv x := by
    ext i
    change Matrix.mulVec N (Matrix.mulVec M x.ofLp) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  right_inv y := by
    ext i
    change Matrix.mulVec M (Matrix.mulVec N y.ofLp) i = y.ofLp i
    rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]

private lemma basisFun_parallelepiped_real {n : ℕ} :
    MeasureTheory.volume.real
      (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hae := ZSpan.fundamentalDomain_ae_parallelepiped b₀
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
  rw [MeasureTheory.measureReal_congr hae]
  have hp : parallelepiped ⇑b₀ = parallelepiped ⇑(EuclideanSpace.basisFun (Fin n) ℝ) := rfl
  rw [MeasureTheory.Measure.real_def, hp, OrthonormalBasis.volume_parallelepiped]
  simp

private lemma covolume_of_matrixBasis {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (M N : Matrix (Fin n) (Fin n) ℝ) (hMN : M * N = 1) (hNM : N * M = 1)
    (hspan : (Λ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ
        (Set.range ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (matrixLinearEquiv M N hMN hNM))) :
        Set (EuclideanSpace ℝ (Fin n)))) :
    ZLattice.covolume Λ.toIntSubmodule = |M.det| := by
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let T := matrixLinearEquiv M N hMN hNM
  let b := b₀.map T
  have hΛ_full : IsFullLattice n Λ := ⟨b, hspan⟩
  have _ := isFullLattice_discrete hΛ_full
  have _ := isFullLattice_isZLattice hΛ_full
  have hΛ_eq : Λ.toIntSubmodule = Submodule.span ℤ (Set.range b) :=
    SetLike.coe_injective (by rw [AddSubgroup.coe_toIntSubmodule, hspan])
  have hFD : MeasureTheory.IsAddFundamentalDomain Λ.toIntSubmodule (ZSpan.fundamentalDomain b)
      MeasureTheory.volume := by
    rw [hΛ_eq]
    exact ZSpan.isAddFundamentalDomain b MeasureTheory.volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ.toIntSubmodule MeasureTheory.volume hFD,
    ZSpan.measureReal_fundamentalDomain b MeasureTheory.volume b₀, basisFun_parallelepiped_real,
    mul_one]
  congr 1
  have hmat : b₀.toMatrix b = M := by
    ext i j
    simp [b₀, b, T, matrixLinearEquiv, Module.Basis.toMatrix_apply,
      EuclideanSpace.basisFun_apply]
  rw [Module.Basis.det_apply, hmat]

private lemma span_eq_of_mem_of_exists_coords {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hmem : ∀ j, b j ∈ Λ)
    (hcoords : ∀ x ∈ Λ, ∃ c : Fin n → ℤ, x = ∑ j, (c j : ℝ) • b j) :
    (Λ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := hcoords x hx
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Int.cast_smul_eq_zsmul ℝ (c j) (b j)]
    exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
  · intro hx
    change x ∈ Submodule.span ℤ (Set.range b) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      exact hmem j
    | zero => exact Λ.zero_mem
    | add _ _ _ _ ha hb => exact Λ.add_mem ha hb
    | smul a _ _ hx' =>
      change a • _ ∈ Λ
      exact Λ.zsmul_mem hx' a

private lemma minNorm_eq_sqrt_two {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ)
    (hlb : ∀ v ∈ Λ, v ≠ 0 → 2 ≤ ‖v‖ ^ 2)
    (hw : ∃ w ∈ Λ, w ≠ 0 ∧ ‖w‖ ^ 2 = 2) :
    minNorm Λ = Real.sqrt 2 := by
  obtain ⟨w, hwΛ, hw0, hw2⟩ := hw
  have hw_norm : ‖w‖ = Real.sqrt 2 := by
    rw [← hw2, Real.sqrt_sq (norm_nonneg w)]
  refine le_antisymm ?_ ?_
  · exact (minNorm_le_norm hΛ hwΛ hw0).trans_eq hw_norm
  · refine le_csInf ⟨‖w‖, w, hwΛ, hw0, rfl⟩ ?_
    rintro _ ⟨v, hvΛ, hv0, rfl⟩
    exact (Real.sqrt_le_left (norm_nonneg v)).mpr (hlb v hvΛ hv0)

private lemma coveringRadius_eq_one {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsFullLattice n Λ)
    (hlb : ∃ x ∈ voronoiCell Λ, ‖x‖ = 1)
    (hub : ∀ x ∈ voronoiCell Λ, ‖x‖ ^ 2 ≤ 1) :
    coveringRadius Λ = 1 := by
  obtain ⟨x0, hx0_vor, hx0_norm⟩ := hlb
  refine le_antisymm ?_ ?_
  · refine coveringRadius_le_of_forall hΛ zero_le_one fun x hx => ?_
    have h1 := hub x hx
    nlinarith [norm_nonneg x]
  · calc (1 : ℝ) = ‖x0‖ := hx0_norm.symm
      _ ≤ coveringRadius Λ := norm_le_coveringRadius hΛ hx0_vor

private lemma coveringRatio_eq_sqrt_two {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hR : coveringRadius Λ = 1) (hmin : minNorm Λ = Real.sqrt 2) :
    coveringRatio Λ = Real.sqrt 2 := by
  rw [coveringRatio, hR, hmin]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

private lemma eisenstein_sqrt2_cor {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω)
    (hR : coveringRadius Λ = 1) (hmin : minNorm Λ = Real.sqrt 2) :
    IsEisensteinLattice Λ ω ∧ coveringRatio Λ = Real.sqrt 2 ∧
      coloringWidth Λ (eisensteinSublattice ω 3 1 Λ) = Real.sqrt (7 / 6) ∧
      (eisensteinSublattice ω 3 1 Λ).relIndex Λ = 7 ^ (n / 2) ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe n (7 ^ (n / 2)) ℓ := by
  have hcov : coveringRatio Λ = Real.sqrt 2 := coveringRatio_eq_sqrt_two hR hmin
  have hthm := thm_eisenstein_identity_proof hn Λ ω hE
  have hidx : (eisensteinSublattice ω 3 1 Λ).relIndex Λ = 7 ^ (n / 2) := by
    have h1 := (hthm.1 3 1 (by decide)).1
    norm_num at h1
    exact h1
  have hwidth : coloringWidth Λ (eisensteinSublattice ω 3 1 Λ) = Real.sqrt (7 / 6) := by
    rw [hthm.2.2.1, hcov, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    norm_num
  have hgt1 : 1 < coloringWidth Λ (eisensteinSublattice ω 3 1 Λ) := by
    rw [hwidth, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprop := prop_width_criterion_proof hn Λ (eisensteinSublattice ω 3 1 Λ) hE.1
    (eisensteinSublattice_isFullLattice hE 3 1 (by decide)) (eisensteinSublattice_le hE 3 1) hgt1
  refine ⟨hE, hcov, hwidth, hidx, fun ℓ h1ℓ hℓ => ?_⟩
  rw [← hidx]
  exact hprop.1 ℓ h1ℓ (by rwa [hwidth])

private lemma int_sq_sub_even (k : ℤ) : ∃ q : ℤ, k ^ 2 - k = 2 * q := by
  rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨2 * a ^ 2 - a, by ring⟩
  · exact ⟨2 * a ^ 2 + a, by ring⟩

private lemma omega_inner_self_local {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (ω x) = -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have h1 : ω x + x = -ω (ω x) := eq_neg_of_add_eq_zero_right (by
    have := hω x; rw [add_assoc] at this; exact this)
  have hsq : ‖ω x + x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h1, norm_neg, ω.norm_map, ω.norm_map]
  rw [norm_add_sq_real, ω.norm_map, real_inner_comm] at hsq
  linarith

private lemma eisensteinMul_norm_sq_local {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hω : ∀ x, ω (ω x) + ω x + x = 0) (a b : ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖eisensteinMul ω a b x‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) * ‖x‖ ^ 2 := by
  simp only [eisensteinMul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change ‖(a : ℝ) • x + (b : ℝ) • ω x‖ ^ 2 = _
  rw [norm_add_sq_real, norm_smul, norm_smul, ω.norm_map,
    real_inner_smul_left, real_inner_smul_right, omega_inner_self_local ω hω x,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  push_cast
  ring

/-! ### `D₄` Lattice Helpers -/

private noncomputable def M4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, -1,  0, -1;
     0,  1, -1,  0;
     0,  0,  1,  0;
     0,  0,  0,  1]

private noncomputable def N4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, 1/2;
       0,   1,   1,   0;
       0,   0,   1,   0;
       0,   0,   0,   1]

private lemma hM4N4 : M4 * N4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M4, N4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma hN4M4 : N4 * M4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M4, N4, Matrix.mul_apply, Fin.sum_univ_four]

private noncomputable def d4_basis : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (matrixLinearEquiv M4 N4 hM4N4 hN4M4)

private lemma d4_basis_apply (j : Fin 4) :
    d4_basis j = WithLp.toLp 2 (fun i => M4 i j) := by
  ext i
  simp [d4_basis, matrixLinearEquiv, EuclideanSpace.basisFun_apply]

private lemma d4_hspan :
    (D4Lattice : Set (EuclideanSpace ℝ (Fin 4))) =
      (Submodule.span ℤ (Set.range d4_basis) : Set (EuclideanSpace ℝ (Fin 4))) := by
  refine span_eq_of_mem_of_exists_coords D4Lattice d4_basis ?_ ?_
  · intro j
    fin_cases j
    · refine ⟨fun i => ⟨![(2 : ℤ), 0, 0, 0] i, by fin_cases i <;> simp [d4_basis_apply, M4]⟩,
        ⟨1, by rw [Fin.sum_univ_four]; simp [d4_basis_apply, M4]⟩⟩
    · refine ⟨fun i => ⟨![(-1 : ℤ), 1, 0, 0] i, by fin_cases i <;> simp [d4_basis_apply, M4]⟩,
        ⟨0, by rw [Fin.sum_univ_four]; simp [d4_basis_apply, M4]⟩⟩
    · refine ⟨fun i => ⟨![(0 : ℤ), -1, 1, 0] i, by fin_cases i <;> simp [d4_basis_apply, M4]⟩,
        ⟨0, by rw [Fin.sum_univ_four]; simp [d4_basis_apply, M4]⟩⟩
    · refine ⟨fun i => ⟨![(-1 : ℤ), 0, 0, 1] i, by fin_cases i <;> simp [d4_basis_apply, M4]⟩,
        ⟨0, by rw [Fin.sum_univ_four]; simp [d4_basis_apply, M4]⟩⟩
  · rintro x ⟨hx, m, hm⟩
    choose k hk using hx
    refine ⟨![m, k 1 + k 2, k 2, k 3], ?_⟩
    rw [Fin.sum_univ_four] at hm
    have hk0 : (k 0 : ℝ) = 2 * (m : ℝ) - (k 1 : ℝ) - (k 2 : ℝ) - (k 3 : ℝ) := by
      rw [← hk 0, ← hk 1, ← hk 2, ← hk 3]; linarith
    ext i
    fin_cases i <;>
      simp [d4_basis_apply, M4, Fin.sum_univ_four, hk, hk0]
    ring

private lemma d4_isFullLattice : IsFullLattice 4 D4Lattice := ⟨d4_basis, d4_hspan⟩

private noncomputable def omega4Fun (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    (-x.ofLp 0 - x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2,
    ( x.ofLp 0 - x.ofLp 1 + x.ofLp 2 - x.ofLp 3) / 2,
    ( x.ofLp 0 - x.ofLp 1 - x.ofLp 2 + x.ofLp 3) / 2,
    ( x.ofLp 0 + x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2
  ]

private lemma omega4Fun_quad (x : EuclideanSpace ℝ (Fin 4)) :
    omega4Fun (omega4Fun x) + omega4Fun x + x = 0 := by
  ext i
  fin_cases i <;> simp [omega4Fun] <;> ring

private noncomputable def omega4 : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearEquiv :=
    { toFun := omega4Fun
      invFun := fun x => omega4Fun (omega4Fun x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [omega4Fun] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [omega4Fun] <;> ring
      left_inv := fun x => by
        have h1 := omega4Fun_quad x
        have h2 := omega4Fun_quad (omega4Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith
      right_inv := fun x => by
        have h1 := omega4Fun_quad x
        have h2 := omega4Fun_quad (omega4Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith }
  norm_map' := fun x => by
    change ‖omega4Fun x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (omega4Fun x).ofLp 0 = (-x.ofLp 0 - x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2 := rfl
    have h1 : (omega4Fun x).ofLp 1 = ( x.ofLp 0 - x.ofLp 1 + x.ofLp 2 - x.ofLp 3) / 2 := rfl
    have h2 : (omega4Fun x).ofLp 2 = ( x.ofLp 0 - x.ofLp 1 - x.ofLp 2 + x.ofLp 3) / 2 := rfl
    have h3 : (omega4Fun x).ofLp 3 = ( x.ofLp 0 + x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2 := rfl
    rw [h0, h1, h2, h3]
    ring

private lemma d4_isEisenstein : IsEisensteinLattice D4Lattice omega4 := by
  refine ⟨d4_isFullLattice, fun x => omega4Fun_quad x, fun x hx => ?_⟩
  rcases hx with ⟨hx, m, hm⟩
  choose k hk using hx
  rw [Fin.sum_univ_four] at hm
  have hsum : k 0 + k 1 + k 2 + k 3 = 2 * m := by
    have hreal : ((k 0 + k 1 + k 2 + k 3 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
      push_cast
      rw [← hk 0, ← hk 1, ← hk 2, ← hk 3]
      exact hm
    exact Int.cast_injective hreal
  have hk0r : (k 0 : ℝ) = 2 * (m : ℝ) - k 1 - k 2 - k 3 := by
    exact_mod_cast (show k 0 = 2 * m - k 1 - k 2 - k 3 by omega)
  refine ⟨fun i => ⟨![-m, m - k 1 - k 3, m - k 1 - k 2, m - k 2 - k 3] i, ?_⟩,
    ⟨m - k 1 - k 2 - k 3, ?_⟩⟩
  · fin_cases i <;>
      simp [omega4, omega4Fun, hk 0, hk 1, hk 2, hk 3, hk0r] <;> ring
  · rw [Fin.sum_univ_four]
    simp [omega4, omega4Fun, hk 0, hk 1, hk 2, hk 3, hk0r]
    ring

private lemma d4_minNorm : minNorm D4Lattice = Real.sqrt 2 := by
  refine minNorm_eq_sqrt_two d4_isFullLattice ?_ ?_
  · rintro v ⟨hv, m, hm⟩ hv0
    choose k hk using hv
    rw [Fin.sum_univ_four] at hm
    have hsum : k 0 + k 1 + k 2 + k 3 = 2 * m := by
      have : ((k 0 + k 1 + k 2 + k 3 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        push_cast; rw [← hk 0, ← hk 1, ← hk 2, ← hk 3]; exact hm
      exact Int.cast_injective this
    obtain ⟨q0, hq0⟩ := int_sq_sub_even (k 0)
    obtain ⟨q1, hq1⟩ := int_sq_sub_even (k 1)
    obtain ⟨q2, hq2⟩ := int_sq_sub_even (k 2)
    obtain ⟨q3, hq3⟩ := int_sq_sub_even (k 3)
    have hsq_pos : 0 < k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
      by_contra hle
      have hz : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = 0 := by
        nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
      have h0 : k 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
      have h1 : k 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0), sq_nonneg (k 2), sq_nonneg (k 3)])
      have h2 : k 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 3)])
      have h3 : k 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)])
      apply hv0
      ext i
      fin_cases i <;> simp [hk, h0, h1, h2, h3]
    have hge2 : (2 : ℤ) ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by omega
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, hk]
    exact_mod_cast hge2
  · refine ⟨WithLp.toLp 2 ![1, 1, 0, 0], ?_, ?_, ?_⟩
    · refine ⟨fun i => ⟨![(1 : ℤ), 1, 0, 0] i, by fin_cases i <;> simp⟩,
        ⟨1, by rw [Fin.sum_univ_four]; norm_num⟩⟩
    · intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp 0) h0
      norm_num at this
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      norm_num

private lemma d4_coveringRadius : coveringRadius D4Lattice = 1 := by
  refine coveringRadius_eq_one d4_isFullLattice ?_ ?_
  · let x0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    refine ⟨x0, ?_, ?_⟩
    · rw [voronoiCell_mem_iff_inner]
      rintro b ⟨hb, m, hm⟩
      choose k hk using hb
      rw [Fin.sum_univ_four] at hm
      have hsum : k 0 + k 1 + k 2 + k 3 = 2 * m := by
        have : ((k 0 + k 1 + k 2 + k 3 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
          push_cast; rw [← hk 0, ← hk 1, ← hk 2, ← hk 3]; exact hm
        exact Int.cast_injective this
      have hne : (k 0 - 1) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≥ 1 := by
        by_contra hlt
        have hz : (k 0 - 1) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = 0 := by
          nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
        have h0 : k 0 - 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
        have h1 : k 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 2), sq_nonneg (k 3)])
        have h2 : k 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 3)])
        have h3 : k 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2)])
        omega
      have hdiff : (1 : ℝ) ≤ ((k 0 - 1) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 : ℤ) := by
        exact_mod_cast hne
      rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, hk]
      norm_num [x0]
      push_cast at hdiff
      linarith
    · rw [← sq_eq_sq₀ (norm_nonneg x0) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      norm_num [x0]
  · intro x hx
    let n : Fin 4 → ℤ := fun i => round (x.ofLp i)
    let r : Fin 4 → ℝ := fun i => x.ofLp i - (n i : ℝ)
    have hr : ∀ i, |r i| ≤ 1 / 2 := fun i => abs_sub_round (x.ofLp i)
    by_cases heven : Even (∑ i : Fin 4, n i)
    · rcases heven with ⟨m, hm⟩
      let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => (n i : ℝ))
      have hv : v ∈ D4Lattice := by
        refine ⟨fun i => ⟨n i, rfl⟩, ⟨m, ?_⟩⟩
        simp only [v]
        exact_mod_cast (show ∑ i : Fin 4, n i = 2 * m by omega)
      have hxv : ‖x‖ ^ 2 ≤ ‖x - v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) (hx v hv) 2
      have hsub : ‖x - v‖ ^ 2 = ∑ i : Fin 4, r i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [v, r, Real.norm_eq_abs, sq_abs]
      have hsum_le : ∑ i : Fin 4, r i ^ 2 ≤ 1 := by
        calc ∑ i : Fin 4, r i ^ 2
            ≤ ∑ _i : Fin 4, ((1 / 2 : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs (r i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
          _ = 1 := by norm_num
      linarith
    · rw [Int.not_even_iff_odd] at heven
      rcases heven with ⟨m, hm⟩
      obtain ⟨j, _, hj_max⟩ := Finset.univ.exists_max_image (fun i : Fin 4 => |r i|)
        Finset.univ_nonempty
      let step : ℤ := if 0 ≤ r j then 1 else -1
      let n' : Fin 4 → ℤ := fun i => if i = j then n j + step else n i
      have hsum_n' : ∑ i : Fin 4, n' i = 2 * (m + (if 0 ≤ r j then 1 else 0)) := by
        have hdiff : ∑ i : Fin 4, n' i = (∑ i : Fin 4, n i) + step := by
          have : ∑ i : Fin 4, (n' i - n i) = step := by
            rw [Finset.sum_eq_single j]
            · simp [n']
            · intro i _ hij; simp [n', hij]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          linarith [Finset.sum_sub_distrib (f := n') (g := n) (s := Finset.univ)]
        rw [hdiff, hm]
        dsimp [step]
        split_ifs <;> ring
      let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => (n' i : ℝ))
      have hv : v ∈ D4Lattice := by
        refine ⟨fun i => ⟨n' i, rfl⟩, ⟨m + (if 0 ≤ r j then 1 else 0), ?_⟩⟩
        simp only [v]
        exact_mod_cast hsum_n'
      have hxv : ‖x‖ ^ 2 ≤ ‖x - v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) (hx v hv) 2
      have hsub : ‖x - v‖ ^ 2 = (1 - |r j|) ^ 2 + ∑ i ∈ Finset.univ.erase j, r i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1
        · simp only [PiLp.sub_apply, v, n', ite_true, Real.norm_eq_abs, sq_abs]
          have hxj : x.ofLp j - ((n j + step : ℤ) : ℝ) = r j - (step : ℝ) := by
            dsimp [r]; push_cast; ring
          rw [hxj]
          by_cases h0 : 0 ≤ r j
          · simp only [step, h0, ite_true, Int.cast_one, abs_of_nonneg h0]
            ring
          · have hlt : r j < 0 := lt_of_not_ge h0
            simp only [step, h0, ite_false, Int.cast_neg, Int.cast_one, abs_of_neg hlt]
            ring
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [v, n', hij, r, Real.norm_eq_abs, sq_abs]
      have hrest : ∑ i ∈ Finset.univ.erase j, r i ^ 2 ≤ 3 * |r j| ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase j, r i ^ 2
            ≤ ∑ _i ∈ Finset.univ.erase j, |r j| ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs (r i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hj_max i (Finset.mem_univ i)) 2
          _ = 3 * |r j| ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_fin, nsmul_eq_mul]
              norm_num
      have hrj_nn : 0 ≤ |r j| := abs_nonneg _
      have hrj_le : |r j| ≤ 1 / 2 := hr j
      have hquad : (1 - |r j|) ^ 2 + 3 * |r j| ^ 2 ≤ 1 := by
        have h1 : 0 ≤ 2 * |r j| * (1 - 2 * |r j|) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      linarith

/-! ### `E₆*` Dual Lattice Helpers -/

private noncomputable def M6u : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ 1,  0,  0,  0,  0, 0;
      0,  1,  0,  0,  0, 0;
      0,  0,  1,  0,  0, 0;
      0,  0,  0,  1,  0, 0;
      0,  0,  0,  0,  1, 0;
     -1, -1, -1, -1, -1, 3]

private noncomputable def N6u : Matrix (Fin 6) (Fin 6) ℝ :=
  !![  1,   0,   0,   0,   0,   0;
       0,   1,   0,   0,   0,   0;
       0,   0,   1,   0,   0,   0;
       0,   0,   0,   1,   0,   0;
       0,   0,   0,   0,   1,   0;
     1/3, 1/3, 1/3, 1/3, 1/3, 1/3]

private lemma hM6uN6u : M6u * N6u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M6u, N6u, Matrix.mul_apply, Fin.sum_univ_six]

private lemma hN6uM6u : N6u * M6u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M6u, N6u, Matrix.mul_apply, Fin.sum_univ_six]

private noncomputable def phi6 :
    EuclideanSpace ℝ (Fin 6) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun x := WithLp.toLp 2 ![
    x.ofLp 0 - x.ofLp 1 / 2, Real.sqrt 3 / 2 * x.ofLp 1,
    x.ofLp 2 - x.ofLp 3 / 2, Real.sqrt 3 / 2 * x.ofLp 3,
    x.ofLp 4 - x.ofLp 5 / 2, Real.sqrt 3 / 2 * x.ofLp 5]
  invFun y := WithLp.toLp 2 ![
    y.ofLp 0 + y.ofLp 1 / Real.sqrt 3, 2 / Real.sqrt 3 * y.ofLp 1,
    y.ofLp 2 + y.ofLp 3 / Real.sqrt 3, 2 / Real.sqrt 3 * y.ofLp 3,
    y.ofLp 4 + y.ofLp 5 / Real.sqrt 3, 2 / Real.sqrt 3 * y.ofLp 5]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  right_inv y := by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

private noncomputable def e6_basis : Module.Basis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6)) :=
  (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis.map
    ((matrixLinearEquiv M6u N6u hM6uN6u hN6uM6u).trans phi6)

private lemma e6_basis_apply (j : Fin 6) :
    e6_basis j = phi6 (WithLp.toLp 2 (fun i => M6u i j)) := by
  simp only [e6_basis, Module.Basis.map_apply, LinearEquiv.trans_apply]
  congr 1
  ext i
  simp [matrixLinearEquiv, EuclideanSpace.basisFun_apply]

private lemma e6_isFullLattice : IsFullLattice 6 E6DualLattice := by
  refine ⟨e6_basis, span_eq_of_mem_of_exists_coords E6DualLattice e6_basis ?_ ?_⟩
  · intro j
    fin_cases j
    · refine ⟨1, 0, 0, 0, 0, -1, ?_⟩
      simp [e6_basis_apply, phi6, M6u]
    · refine ⟨0, 1, 0, 0, 0, -1, ?_⟩
      simp [e6_basis_apply, phi6, M6u]
    · refine ⟨0, 0, 1, 0, 0, -1, ?_⟩
      simp [e6_basis_apply, phi6, M6u]
    · refine ⟨0, 0, 0, 1, 0, -1, ?_⟩
      simp [e6_basis_apply, phi6, M6u]
    · refine ⟨0, 0, 0, 0, 1, -1, ?_⟩
      simp [e6_basis_apply, phi6, M6u]
    · refine ⟨0, 0, 0, 0, 0, 3, ?_⟩
      simp [e6_basis_apply, phi6, M6u]
  · rintro x ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, ⟨q, hq⟩⟩
    refine ⟨![a0, b0, a1, b1, a2, q], ?_⟩
    have hb2 : b2 = 3 * q - a0 - b0 - a1 - b1 - a2 := by omega
    ext i
    fin_cases i <;>
      simp [e6_basis_apply, phi6, M6u, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5, hb2] <;> ring

private noncomputable def omega6Fun (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![
    -(1 / 2 : ℝ) * x.ofLp 0 - (Real.sqrt 3 / 2) * x.ofLp 1,
    (Real.sqrt 3 / 2) * x.ofLp 0 - (1 / 2 : ℝ) * x.ofLp 1,
    -(1 / 2 : ℝ) * x.ofLp 2 - (Real.sqrt 3 / 2) * x.ofLp 3,
    (Real.sqrt 3 / 2) * x.ofLp 2 - (1 / 2 : ℝ) * x.ofLp 3,
    -(1 / 2 : ℝ) * x.ofLp 4 - (Real.sqrt 3 / 2) * x.ofLp 5,
    (Real.sqrt 3 / 2) * x.ofLp 4 - (1 / 2 : ℝ) * x.ofLp 5
  ]

private lemma omega6Fun_quad (x : EuclideanSpace ℝ (Fin 6)) :
    omega6Fun (omega6Fun x) + omega6Fun x + x = 0 := by
  ext i
  fin_cases i <;> simp [omega6Fun] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

private noncomputable def omega6 : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toLinearEquiv :=
    { toFun := omega6Fun
      invFun := fun x => omega6Fun (omega6Fun x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [omega6Fun] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [omega6Fun] <;> ring
      left_inv := fun x => by
        have h1 := omega6Fun_quad x
        have h2 := omega6Fun_quad (omega6Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith
      right_inv := fun x => by
        have h1 := omega6Fun_quad x
        have h2 := omega6Fun_quad (omega6Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith }
  norm_map' := fun x => by
    change ‖omega6Fun x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_six, Fin.sum_univ_six]
    simp [omega6Fun, Real.norm_eq_abs, sq_abs]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring

private lemma e6_isEisenstein : IsEisensteinLattice E6DualLattice omega6 := by
  refine ⟨e6_isFullLattice, fun x => omega6Fun_quad x, fun x hx => ?_⟩
  rcases hx with ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, hd⟩
  refine ⟨-b0, a0 - b0, -b1, a1 - b1, -b2, a2 - b2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [omega6, omega6Fun, h0, h1]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [omega6, omega6Fun, h0, h1]; ring
  · simp [omega6, omega6Fun, h2, h3]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [omega6, omega6Fun, h2, h3]; ring
  · simp [omega6, omega6Fun, h4, h5]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [omega6, omega6Fun, h4, h5]; ring
  · have hsub : (-b0 + (a0 - b0) + -b1 + (a1 - b1) + -b2 + (a2 - b2)) =
        (a0 + b0 + a1 + b1 + a2 + b2) - 3 * (b0 + b1 + b2) := by ring
    rw [hsub]
    exact dvd_sub hd ⟨b0 + b1 + b2, by ring⟩

private lemma e6_norm_sq_formula {x : EuclideanSpace ℝ (Fin 6)} {a0 b0 a1 b1 a2 b2 : ℤ}
    (h0 : x.ofLp 0 = (a0 : ℝ) - (b0 : ℝ) / 2) (h1 : x.ofLp 1 = Real.sqrt 3 / 2 * (b0 : ℝ))
    (h2 : x.ofLp 2 = (a1 : ℝ) - (b1 : ℝ) / 2) (h3 : x.ofLp 3 = Real.sqrt 3 / 2 * (b1 : ℝ))
    (h4 : x.ofLp 4 = (a2 : ℝ) - (b2 : ℝ) / 2) (h5 : x.ofLp 5 = Real.sqrt 3 / 2 * (b2 : ℝ)) :
    ‖x‖ ^ 2 = (((a0 ^ 2 - a0 * b0 + b0 ^ 2) + (a1 ^ 2 - a1 * b1 + b1 ^ 2) +
      (a2 ^ 2 - a2 * b2 + b2 ^ 2) : ℤ) : ℝ) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2, h3, h4, h5]
  push_cast
  nlinarith [hsq3]

private lemma e6_minNorm : minNorm E6DualLattice = Real.sqrt 2 := by
  refine minNorm_eq_sqrt_two e6_isFullLattice ?_ ?_
  · rintro v ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, hd⟩ hv0
    have hnsq := e6_norm_sq_formula h0 h1 h2 h3 h4 h5
    set N0 : ℤ := a0 ^ 2 - a0 * b0 + b0 ^ 2
    set N1 : ℤ := a1 ^ 2 - a1 * b1 + b1 ^ 2
    set N2 : ℤ := a2 ^ 2 - a2 * b2 + b2 ^ 2
    have hnn : ∀ a b : ℤ, 0 ≤ a ^ 2 - a * b + b ^ 2 := fun a b => by
      have : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
      nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have hzero : ∀ a b : ℤ, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
      have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * a - b)])
      subst hb
      have ha : a = 0 := sq_eq_zero_iff.mp (by linarith)
      exact ⟨ha, rfl⟩
    have hpos : 0 < N0 + N1 + N2 := by
      by_contra hle
      have hz : N0 + N1 + N2 = 0 := by linarith [hnn a0 b0, hnn a1 b1, hnn a2 b2]
      have hN0 : N0 = 0 := by linarith [hnn a0 b0, hnn a1 b1, hnn a2 b2]
      have hN1 : N1 = 0 := by linarith [hnn a0 b0, hnn a1 b1, hnn a2 b2]
      have hN2 : N2 = 0 := by linarith [hnn a0 b0, hnn a1 b1, hnn a2 b2]
      rcases hzero a0 b0 hN0 with ⟨rfl, rfl⟩
      rcases hzero a1 b1 hN1 with ⟨rfl, rfl⟩
      rcases hzero a2 b2 hN2 with ⟨rfl, rfl⟩
      apply hv0
      ext i
      fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
    have hnot1 : N0 + N1 + N2 ≠ 1 := by
      intro heq1
      rcases hd with ⟨q, hq⟩
      have hmod : ∀ a b : ℤ, a ^ 2 - a * b + b ^ 2 = 1 → (a + b) ^ 2 = 1 + 3 * a * b := fun a b h => by
        linarith
      have h0le := hnn a0 b0
      have h1le := hnn a1 b1
      have h2le := hnn a2 b2
      have hcases : (N0 = 1 ∧ N1 = 0 ∧ N2 = 0) ∨ (N0 = 0 ∧ N1 = 1 ∧ N2 = 0) ∨
          (N0 = 0 ∧ N1 = 0 ∧ N2 = 1) := by omega
      rcases hcases with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
      · rcases hzero a1 b1 hB with ⟨rfl, rfl⟩; rcases hzero a2 b2 hC with ⟨rfl, rfl⟩
        have hsq := hmod a0 b0 hA
        have h3q : a0 + b0 = 3 * q := by omega
        rw [h3q] at hsq
        have h3dvd : 3 * (3 * q ^ 2 - a0 * b0) = 1 := by linarith
        omega
      · rcases hzero a0 b0 hA with ⟨rfl, rfl⟩; rcases hzero a2 b2 hC with ⟨rfl, rfl⟩
        have hsq := hmod a1 b1 hB
        have h3q : a1 + b1 = 3 * q := by omega
        rw [h3q] at hsq
        have h3dvd : 3 * (3 * q ^ 2 - a1 * b1) = 1 := by linarith
        omega
      · rcases hzero a0 b0 hA with ⟨rfl, rfl⟩; rcases hzero a1 b1 hB with ⟨rfl, rfl⟩
        have hsq := hmod a2 b2 hC
        have h3q : a2 + b2 = 3 * q := by omega
        rw [h3q] at hsq
        have h3dvd : 3 * (3 * q ^ 2 - a2 * b2) = 1 := by linarith
        omega
    have hge2 : (2 : ℤ) ≤ N0 + N1 + N2 := by omega
    rw [hnsq]
    exact_mod_cast hge2
  · refine ⟨WithLp.toLp 2 ![1, 0, -1, 0, 0, 0], ?_, ?_, ?_⟩
    · refine ⟨1, 0, -1, 0, 0, 0, ?_⟩
      norm_num
    · intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v.ofLp 0) h0
      norm_num at this
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
      norm_num

private lemma hexCell_norm_sq_le_local {z : ℂ} (hz : z ∈ hexCell) : ‖z‖ ^ 2 ≤ 1 / 3 := by
  have hsq_iff : ∀ a b : ℤ,
      (‖z‖ ≤ ‖z - ((a : ℂ) + (b : ℂ) * omegaC)‖) ↔
        2 * (z.re * ((a : ℝ) - (b : ℝ) / 2) + z.im * (Real.sqrt 3 / 2 * (b : ℝ))) ≤
          ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    intro a b
    set u : ℂ := (a : ℂ) + (b : ℂ) * omegaC
    have hre : u.re = (a : ℝ) - (b : ℝ) / 2 := by simp [u, omegaC]; ring
    have him : u.im = Real.sqrt 3 / 2 * (b : ℝ) := by simp [u, omegaC]; ring
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have husq : u.re ^ 2 + u.im ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
      rw [hre, him]; push_cast; nlinarith [hsq3]
    rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg (z - u)),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, hre, him]
    rw [hre, him] at husq
    constructor <;> intro h <;> linarith
  have h10 := (hsq_iff 1 0).mp (hz 1 0)
  have hn10 := (hsq_iff (-1) 0).mp (hz (-1) 0)
  have h01 := (hsq_iff 0 1).mp (hz 0 1)
  have h0n1 := (hsq_iff 0 (-1)).mp (hz 0 (-1))
  have h11 := (hsq_iff 1 1).mp (hz 1 1)
  have hn11 := (hsq_iff (-1) (-1)).mp (hz (-1) (-1))
  norm_num at h10 hn10 h01 h0n1 h11 hn11
  have hre : |z.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : |z.re| + Real.sqrt 3 * |z.im| ≤ 1 := by
    rcases le_total 0 z.re with h1 | h1 <;> rcases le_total 0 z.im with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
  have him : Real.sqrt 3 * |z.im| ≤ 1 - |z.re| := by linarith
  have him_sq : 3 * z.im ^ 2 ≤ (1 - |z.re|) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) him 2
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_abs z.im]
  have hre0 : 0 ≤ |z.re| := abs_nonneg z.re
  have h3z : 3 * (z.re ^ 2 + z.im ^ 2) ≤ 1 := by
    have : 4 * |z.re| ^ 2 - 2 * |z.re| ≤ 0 := by nlinarith
    nlinarith [sq_abs z.re]
  rw [Complex.sq_norm, Complex.normSq_apply]
  linarith

private lemma exists_eisenstein_hexCell (z : ℂ) :
    ∃ a b : ℤ, z - ((a : ℂ) + (b : ℂ) * omegaC) ∈ hexCell := by
  let phi2 : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 1 / 2, Real.sqrt 3 / 2 * x.ofLp 1]
      invFun := fun y =>
        WithLp.toLp 2 ![y.ofLp 0 + y.ofLp 1 / Real.sqrt 3, 2 / Real.sqrt 3 * y.ofLp 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        have hs3 : Real.sqrt 3 ≠ 0 := by positivity
        ext i; fin_cases i
        · simp; field_simp; ring
        · simp; field_simp
      right_inv := fun y => by
        have hs3 : Real.sqrt 3 ≠ 0 := by positivity
        ext i; fin_cases i
        · simp; field_simp; ring
        · simp; field_simp }
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map phi2
  let Λ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hΛ : IsFullLattice 2 Λ := ⟨b, rfl⟩
  let zVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.re, z.im]
  obtain ⟨v, hvΛ, hv_vor⟩ := exists_nearest_lattice_point hΛ zVec
  have hv_span : v ∈ Submodule.span ℤ (Set.range b) := hvΛ
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
  rcases hv_span with ⟨c, rfl⟩
  refine ⟨c 0, c 1, fun d e => ?_⟩
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, phi2, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2] := by
    ext i; fin_cases i <;> simp [b, phi2, EuclideanSpace.basisFun_apply]
  let u : EuclideanSpace ℝ (Fin 2) := (d : ℤ) • b 0 + (e : ℤ) • b 1
  have huΛ : u ∈ Λ :=
    Λ.add_mem (Λ.zsmul_mem (Submodule.subset_span ⟨0, rfl⟩) d)
      (Λ.zsmul_mem (Submodule.subset_span ⟨1, rfl⟩) e)
  have hle := hv_vor u huΛ
  have hw_eq : zVec - ∑ i : Fin 2, c i • b i =
      WithLp.toLp 2 ![(z - ((c 0 : ℂ) + (c 1 : ℂ) * omegaC)).re,
        (z - ((c 0 : ℂ) + (c 1 : ℂ) * omegaC)).im] := by
    ext i
    fin_cases i <;>
      simp [zVec, Fin.sum_univ_two, hb0, hb1, omegaC, ← Int.cast_smul_eq_zsmul ℝ]
  have hwu_eq : (zVec - ∑ i : Fin 2, c i • b i) - u =
      WithLp.toLp 2 ![(z - ((c 0 : ℂ) + (c 1 : ℂ) * omegaC) - ((d : ℂ) + (e : ℂ) * omegaC)).re,
        (z - ((c 0 : ℂ) + (c 1 : ℂ) * omegaC) - ((d : ℂ) + (e : ℂ) * omegaC)).im] := by
    rw [hw_eq]
    ext i
    fin_cases i <;>
      simp [u, hb0, hb1, omegaC, ← Int.cast_smul_eq_zsmul ℝ]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have hle2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [hwu_eq, hw_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two] at hle2
  simpa [Real.norm_eq_abs, sq_abs, sq] using hle2

private lemma e6_slot_bound_le_A {m1 m2 A : ℝ}
    (hm1A : m1 ≤ A) (hm2A : m2 ≤ A) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) :
    (4 / 3 : ℝ) * (m1 ^ 2 - m1 * m2 + m2 ^ 2) ≤ (4 / 3 : ℝ) * A ^ 2 := by
  have h : m1 ^ 2 - m1 * m2 + m2 ^ 2 ≤ A ^ 2 := by
    rcases le_total m1 m2 with h12 | h21 <;> nlinarith
  linarith

private lemma e6_slot_bound_gt_A {m1 m2 A : ℝ}
    (hm1A : m1 ≤ A) (h21 : m2 ≤ 2 * m1) :
    (4 / 3 : ℝ) * (m1 ^ 2 - m1 * m2 + m2 ^ 2) ≤ (4 / 3 : ℝ) * (A ^ 2 - A * m2 + m2 ^ 2) := by
  have hdiff : (A ^ 2 - A * m2 + m2 ^ 2) - (m1 ^ 2 - m1 * m2 + m2 ^ 2) =
      (A - m1) * (A + m1 - m2) := by ring
  have h : 0 ≤ (A - m1) * (A + m1 - m2) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma e6_slot_le_4A2 {x y A : ℝ}
    (hx : 0 ≤ x) (hxA : x ≤ A) (hy : 0 ≤ y) (hyx : y ≤ 2 * x) :
    (4 / 3 : ℝ) * (x ^ 2 - x * y + y ^ 2) ≤ 4 * A ^ 2 := by
  rcases le_total y A with hyA | hyA
  · have := e6_slot_bound_le_A hxA hyA hx hy
    nlinarith
  · have := e6_slot_bound_gt_A hxA hyx
    have : y ≤ 2 * A := by linarith
    nlinarith

private lemma e6_slot_le_secant_le_quarter {x y A : ℝ}
    (hx : 0 ≤ x) (hxA : x ≤ A) (hy : 0 ≤ y) (hyx : y ≤ 2 * x) :
    (4 / 3 : ℝ) * (x ^ 2 - x * y + y ^ 2) ≤
      (4 / 3 : ℝ) * A ^ 2 + (8 / 3 : ℝ) * A * max 0 (y - A) := by
  rcases le_total y A with hyA | hyA
  · rw [max_eq_left (by linarith), mul_zero, add_zero]
    exact e6_slot_bound_le_A hxA hyA hx hy
  · rw [max_eq_right (by linarith)]
    have hg := e6_slot_bound_gt_A hxA hyx
    have hid : (4 / 3 : ℝ) * A ^ 2 + (8 / 3 : ℝ) * A * (y - A) -
        (4 / 3 : ℝ) * (A ^ 2 - A * y + y ^ 2) = (4 / 3 : ℝ) * (y - A) * (2 * A - y) := by ring
    have hpos : 0 ≤ (4 / 3 : ℝ) * (y - A) * (2 * A - y) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith

private lemma e6_slot_le_secant_ge_quarter {x y A : ℝ}
    (hx : 0 ≤ x) (hxA : x ≤ A) (hy : 0 ≤ y) (hyhalf : y ≤ 1 / 2) (hyx : y ≤ 2 * x) :
    (4 / 3 : ℝ) * (x ^ 2 - x * y + y ^ 2) ≤
      (4 / 3 : ℝ) * A ^ 2 + (2 / 3 : ℝ) * max 0 (y - A) := by
  rcases le_total y A with hyA | hyA
  · rw [max_eq_left (by linarith), mul_zero, add_zero]
    exact e6_slot_bound_le_A hxA hyA hx hy
  · rw [max_eq_right (by linarith)]
    have hg := e6_slot_bound_gt_A hxA hyx
    have hid : (4 / 3 : ℝ) * A ^ 2 + (2 / 3 : ℝ) * (y - A) -
        (4 / 3 : ℝ) * (A ^ 2 - A * y + y ^ 2) = (4 / 3 : ℝ) * (y - A) * (1 / 2 - y) := by ring
    have hpos : 0 ≤ (4 / 3 : ℝ) * (y - A) * (1 / 2 - y) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith

private lemma e6_one_gt_A {A m : ℝ} (hA0 : 1 / 6 ≤ A) (hA1 : A ≤ 1 / 2)
    (hAm : A ≤ m) (hm2A : m ≤ 2 * A) (hmhalf : m ≤ 1 / 2) :
    (8 / 3 : ℝ) * A ^ 2 + (4 / 3 : ℝ) * (A ^ 2 - A * m + m ^ 2) ≤ 2 * A := by
  rcases le_total A (1 / 4) with hq | hq
  · have h1 : m * (m - A) ≤ 2 * A * (2 * A - A) := by nlinarith
    nlinarith
  · have hdiff : (A ^ 2 - A * (1 / 2) + (1 / 2) ^ 2) - (A ^ 2 - A * m + m ^ 2) =
        (1 / 2 - m) * (1 / 2 + m - A) := by ring
    have hpos : 0 ≤ (1 / 2 - m) * (1 / 2 + m - A) :=
      mul_nonneg (by linarith) (by linarith)
    have hpoly : (2 * A - 1) * (2 * A - 1 / 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith

private lemma e6_two_gt_A {A ya yb yc D B : ℝ}
    (hA16 : 1 / 6 ≤ A) (hA_half : A ≤ 1 / 2)
    (hAa : A ≤ ya) (hAb : A ≤ yb) (hca : yc ≤ ya) (hcb : yc ≤ yb) (habB : ya + yb ≤ B)
    (hD_le1 : A ≤ 1 / 4 →
      D ≤ 4 * A ^ 2 + (8 / 3 : ℝ) * A * ((ya - A) + (yb - A) + max 0 (yc - A)))
    (hD_le2 : 1 / 4 ≤ A →
      D ≤ 4 * A ^ 2 + (2 / 3 : ℝ) * ((ya - A) + (yb - A) + max 0 (yc - A))) :
    D ≤ 2 * A ∨ D + 1 ≤ 2 * B := by
  by_cases hD : D ≤ 2 * A
  · exact Or.inl hD
  · right
    have hDgt : 2 * A < D := lt_of_not_ge hD
    have htsum : (ya - A) + (yb - A) + max 0 (yc - A) ≤ (3 / 2 : ℝ) * ((ya - A) + (yb - A)) := by
      have h1 : max 0 (yc - A) ≤ ya - A := max_le (by linarith) (by linarith)
      have h2 : max 0 (yc - A) ≤ yb - A := max_le (by linarith) (by linarith)
      linarith
    rcases le_total A (1 / 4) with hAq | hAq
    · have h1 := hD_le1 hAq
      have hmul : (8 / 3 : ℝ) * A * ((ya - A) + (yb - A) + max 0 (yc - A)) ≤
          4 * A * (ya + yb - 2 * A) := by
        have hposA : 0 ≤ (8 / 3 : ℝ) * A := by linarith
        nlinarith [mul_le_mul_of_nonneg_left htsum hposA]
      have hD_bound : D ≤ 4 * A ^ 2 + 4 * A * (ya + yb - 2 * A) := by linarith
      have hyab : 1 + 2 * A < 2 * (ya + yb) := by nlinarith
      have hpoly : (1 - 2 * A) * (2 * (ya + yb) - (1 + 2 * A)) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have h1 := hD_le2 hAq
      have hD_bound : D ≤ 4 * A ^ 2 + (ya + yb - 2 * A) := by linarith
      have hyab : 4 * A - 4 * A ^ 2 < ya + yb := by linarith
      have hpoly : (2 * A - 1) * (4 * A - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith

private lemma e6_covering_core
    (m1_0 m1_1 m1_2 m2_0 m2_1 m2_2 : ℝ)
    (hm1 : (0 ≤ m1_0 ∧ m1_0 ≤ 1 / 2) ∧ (0 ≤ m1_1 ∧ m1_1 ≤ 1 / 2) ∧ (0 ≤ m1_2 ∧ m1_2 ≤ 1 / 2))
    (hm2 : (0 ≤ m2_0 ∧ m2_0 ≤ 1 / 2) ∧ (0 ≤ m2_1 ∧ m2_1 ≤ 1 / 2) ∧ (0 ≤ m2_2 ∧ m2_2 ≤ 1 / 2))
    (h12 : (m1_0 ≤ 2 * m2_0 ∧ m2_0 ≤ 2 * m1_0) ∧ (m1_1 ≤ 2 * m2_1 ∧ m2_1 ≤ 2 * m1_1) ∧
      (m1_2 ≤ 2 * m2_2 ∧ m2_2 ≤ 2 * m1_2)) :
    let d0 := (4 / 3 : ℝ) * (m1_0 ^ 2 - m1_0 * m2_0 + m2_0 ^ 2)
    let d1 := (4 / 3 : ℝ) * (m1_1 ^ 2 - m1_1 * m2_1 + m2_1 ^ 2)
    let d2 := (4 / 3 : ℝ) * (m1_2 ^ 2 - m1_2 * m2_2 + m2_2 ^ 2)
    let A := max m1_0 (max m1_1 m1_2)
    let B := max (m2_0 + m2_1) (max (m2_0 + m2_2) (m2_1 + m2_2))
    d0 + d1 + d2 ≤ 2 * A ∨ d0 + d1 + d2 + 1 ≤ 2 * B := by
  intro d0 d1 d2 A B
  have hA0 : 0 ≤ A := le_trans hm1.1.1 (le_max_left _ _)
  have hA_half : A ≤ 1 / 2 := max_le hm1.1.2 (max_le hm1.2.1.2 hm1.2.2.2)
  have hm1_A0 : m1_0 ≤ A := le_max_left _ _
  have hm1_A1 : m1_1 ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm1_A2 : m1_2 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hAsmall : A ≤ 1 / 6
  · left
    have hd0 := e6_slot_le_4A2 hm1.1.1 hm1_A0 hm2.1.1 h12.1.2
    have hd1 := e6_slot_le_4A2 hm1.2.1.1 hm1_A1 hm2.2.1.1 h12.2.1.2
    have hd2 := e6_slot_le_4A2 hm1.2.2.1 hm1_A2 hm2.2.2.1 h12.2.2.2
    have h12A : 12 * A ^ 2 ≤ 2 * A := by nlinarith
    dsimp [d0, d1, d2]
    linarith
  · have hA16 : 1 / 6 ≤ A := (not_le.mp hAsmall).le
    have hcase : ∀ (xa ya xb yb xc yc : ℝ),
        (0 ≤ xa ∧ xa ≤ A ∧ 0 ≤ ya ∧ ya ≤ 1 / 2 ∧ ya ≤ 2 * xa) →
        (0 ≤ xb ∧ xb ≤ A ∧ 0 ≤ yb ∧ yb ≤ 1 / 2 ∧ yb ≤ 2 * xb) →
        (0 ≤ xc ∧ xc ≤ A ∧ 0 ≤ yc ∧ yc ≤ 1 / 2 ∧ yc ≤ 2 * xc) →
        yc ≤ ya → yc ≤ yb → ya + yb ≤ B →
        ((4 / 3 : ℝ) * (xa ^ 2 - xa * ya + ya ^ 2) +
         (4 / 3 : ℝ) * (xb ^ 2 - xb * yb + yb ^ 2) +
         (4 / 3 : ℝ) * (xc ^ 2 - xc * yc + yc ^ 2) ≤ 2 * A) ∨
        ((4 / 3 : ℝ) * (xa ^ 2 - xa * ya + ya ^ 2) +
         (4 / 3 : ℝ) * (xb ^ 2 - xb * yb + yb ^ 2) +
         (4 / 3 : ℝ) * (xc ^ 2 - xc * yc + yc ^ 2) + 1 ≤ 2 * B) := by
      intro xa ya xb yb xc yc ha hb hc hca hcb habB
      by_cases hya : ya ≤ A
      · left
        have hda := e6_slot_bound_le_A ha.2.1 hya ha.1 ha.2.2.1
        have hdc := e6_slot_bound_le_A hc.2.1 (le_trans hca hya) hc.1 hc.2.2.1
        rcases le_total yb A with hyb | hyb
        · have hdb := e6_slot_bound_le_A hb.2.1 hyb hb.1 hb.2.2.1
          have h4A : 4 * A ^ 2 ≤ 2 * A := by nlinarith
          linarith
        · have hdb := e6_slot_bound_gt_A hb.2.1 hb.2.2.2.2
          have h1 := e6_one_gt_A hA16 hA_half hyb (by linarith [hb.2.1]) hb.2.2.2.1
          linarith
      · by_cases hyb : yb ≤ A
        · left
          have hdb := e6_slot_bound_le_A hb.2.1 hyb hb.1 hb.2.2.1
          have hdc := e6_slot_bound_le_A hc.2.1 (le_trans hcb hyb) hc.1 hc.2.2.1
          have hya' : A ≤ ya := (not_le.mp hya).le
          have hda := e6_slot_bound_gt_A ha.2.1 ha.2.2.2.2
          have h1 := e6_one_gt_A hA16 hA_half hya' (by linarith [ha.2.1]) ha.2.2.2.1
          linarith
        · have hya' : A ≤ ya := (not_le.mp hya).le
          have hyb' : A ≤ yb := (not_le.mp hyb).le
          refine e6_two_gt_A hA16 hA_half hya' hyb' hca hcb habB (fun _ => ?_) (fun _ => ?_)
          · have hda := e6_slot_le_secant_le_quarter ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2
            have hdb := e6_slot_le_secant_le_quarter hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.2
            have hdc := e6_slot_le_secant_le_quarter hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2
            rw [max_eq_right (by linarith : 0 ≤ ya - A)] at hda
            rw [max_eq_right (by linarith : 0 ≤ yb - A)] at hdb
            linarith
          · have hda := e6_slot_le_secant_ge_quarter ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
            have hdb := e6_slot_le_secant_ge_quarter hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
            have hdc := e6_slot_le_secant_ge_quarter hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
            rw [max_eq_right (by linarith : 0 ≤ ya - A)] at hda
            rw [max_eq_right (by linarith : 0 ≤ yb - A)] at hdb
            linarith
    rcases le_total m2_0 m2_1 with h01 | h10
    · rcases le_total m2_0 m2_2 with h02 | h20
      · have h := hcase m1_1 m2_1 m1_2 m2_2 m1_0 m2_0
          ⟨hm1.2.1.1, hm1_A1, hm2.2.1.1, hm2.2.1.2, h12.2.1.2⟩
          ⟨hm1.2.2.1, hm1_A2, hm2.2.2.1, hm2.2.2.2, h12.2.2.2⟩
          ⟨hm1.1.1, hm1_A0, hm2.1.1, hm2.1.2, h12.1.2⟩
          h01 h02 (le_trans (le_max_right _ _) (le_max_right _ _))
        rcases h with h | h <;> [left; right] <;> dsimp [d0, d1, d2] <;> linarith
      · have h := hcase m1_0 m2_0 m1_1 m2_1 m1_2 m2_2
          ⟨hm1.1.1, hm1_A0, hm2.1.1, hm2.1.2, h12.1.2⟩
          ⟨hm1.2.1.1, hm1_A1, hm2.2.1.1, hm2.2.1.2, h12.2.1.2⟩
          ⟨hm1.2.2.1, hm1_A2, hm2.2.2.1, hm2.2.2.2, h12.2.2.2⟩
          h20 (le_trans h20 h01) (le_max_left _ _)
        rcases h with h | h <;> [left; right] <;> dsimp [d0, d1, d2] <;> linarith
    · rcases le_total m2_1 m2_2 with h12' | h21'
      · have h := hcase m1_0 m2_0 m1_2 m2_2 m1_1 m2_1
          ⟨hm1.1.1, hm1_A0, hm2.1.1, hm2.1.2, h12.1.2⟩
          ⟨hm1.2.2.1, hm1_A2, hm2.2.2.1, hm2.2.2.2, h12.2.2.2⟩
          ⟨hm1.2.1.1, hm1_A1, hm2.2.1.1, hm2.2.1.2, h12.2.1.2⟩
          h10 h12' (le_trans (le_max_left _ _) (le_max_right _ _))
        rcases h with h | h <;> [left; right] <;> dsimp [d0, d1, d2] <;> linarith
      · have h := hcase m1_0 m2_0 m1_1 m2_1 m1_2 m2_2
          ⟨hm1.1.1, hm1_A0, hm2.1.1, hm2.1.2, h12.1.2⟩
          ⟨hm1.2.1.1, hm1_A1, hm2.2.1.1, hm2.2.1.2, h12.2.1.2⟩
          ⟨hm1.2.2.1, hm1_A2, hm2.2.2.1, hm2.2.2.2, h12.2.2.2⟩
          (le_trans h21' h10) h21' (le_max_left _ _)
        rcases h with h | h <;> [left; right] <;> dsimp [d0, d1, d2] <;> linarith

private lemma e6_hex_slot_params {w : ℂ} (hw : w ∈ hexCell) :
    ∃ m1 m2 : ℝ, (0 ≤ m1 ∧ m1 ≤ 1 / 2) ∧ (0 ≤ m2 ∧ m2 ≤ 1 / 2) ∧
      (m1 ≤ 2 * m2 ∧ m2 ≤ 2 * m1) ∧
      ‖w‖ ^ 2 = (4 / 3 : ℝ) * (m1 ^ 2 - m1 * m2 + m2 ^ 2) ∧
      (∃ s1 s2 : ℤ, (3 : ℤ) ∣ (s1 + s2 - 1) ∧
        ‖w - ((s1 : ℂ) + (s2 : ℂ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * m1) ∧
      (∃ t1 t2 : ℤ, (3 : ℤ) ∣ (t1 + t2 + 1) ∧
        ‖w - ((t1 : ℂ) + (t2 : ℂ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * m2) := by
  let l1 : ℝ := w.re
  let l2 : ℝ := -(1 / 2 : ℝ) * w.re + Real.sqrt 3 / 2 * w.im
  let l3 : ℝ := -(1 / 2 : ℝ) * w.re - Real.sqrt 3 / 2 * w.im
  let m1 : ℝ := max l1 (max l2 l3)
  let m2 : ℝ := max (-l1) (max (-l2) (-l3))
  have hsum : l1 + l2 + l3 = 0 := by dsimp [l1, l2, l3]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdist_unit : ∀ a b : ℤ,
      ‖w - ((a : ℂ) + (b : ℂ) * omegaC)‖ ^ 2 =
        ‖w‖ ^ 2 + ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) -
          2 * (w.re * ((a : ℝ) - (b : ℝ) / 2) + w.im * (Real.sqrt 3 / 2 * (b : ℝ))) := by
    intro a b
    set u : ℂ := (a : ℂ) + (b : ℂ) * omegaC
    have hre : u.re = (a : ℝ) - (b : ℝ) / 2 := by simp [u, omegaC]; ring
    have him : u.im = Real.sqrt 3 / 2 * (b : ℝ) := by simp [u, omegaC]; ring
    have husq : u.re ^ 2 + u.im ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
      rw [hre, him]; push_cast; nlinarith [hsq3]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, hre, him]
    rw [hre, him] at husq
    linarith
  have hd1 : ‖w - ((1 : ℤ) + (0 : ℤ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * l1 := by
    rw [hdist_unit 1 0]; dsimp [l1]; norm_num
  have hd2 : ‖w - ((0 : ℤ) + (1 : ℤ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * l2 := by
    rw [hdist_unit 0 1]; dsimp [l2]; norm_num; ring
  have hd3 : ‖w - ((-1 : ℤ) + (-1 : ℤ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * l3 := by
    rw [hdist_unit (-1) (-1)]; dsimp [l3]; norm_num; ring
  have hdn1 : ‖w - ((-1 : ℤ) + (0 : ℤ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * (-l1) := by
    rw [hdist_unit (-1) 0]; dsimp [l1]; norm_num
  have hdn2 : ‖w - ((0 : ℤ) + (-1 : ℤ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * (-l2) := by
    rw [hdist_unit 0 (-1)]; dsimp [l2]; norm_num; ring
  have hdn3 : ‖w - ((1 : ℤ) + (1 : ℤ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * (-l3) := by
    rw [hdist_unit 1 1]; dsimp [l3]; norm_num; ring
  have hle_half : ∀ l : ℝ, ∀ a b : ℤ,
      ‖w - ((a : ℂ) + (b : ℂ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * l → l ≤ 1 / 2 := by
    intro l a b hdb
    have hhw := pow_le_pow_left₀ (norm_nonneg w) (hw a b) 2
    linarith
  have hl1_le : l1 ≤ 1 / 2 := hle_half l1 1 0 hd1
  have hl2_le : l2 ≤ 1 / 2 := hle_half l2 0 1 hd2
  have hl3_le : l3 ≤ 1 / 2 := hle_half l3 (-1) (-1) hd3
  have hnl1_le : -l1 ≤ 1 / 2 := hle_half (-l1) (-1) 0 hdn1
  have hnl2_le : -l2 ≤ 1 / 2 := hle_half (-l2) 0 (-1) hdn2
  have hnl3_le : -l3 ≤ 1 / 2 := hle_half (-l3) 1 1 hdn3
  have hm1_0 : 0 ≤ m1 := by
    by_contra hlt
    have : l1 < 0 ∧ l2 < 0 ∧ l3 < 0 := by
      exact ⟨by linarith [le_max_left l1 (max l2 l3)],
        by linarith [le_trans (le_max_left l2 l3) (le_max_right l1 _)],
        by linarith [le_trans (le_max_right l2 l3) (le_max_right l1 _)]⟩
    linarith
  have hm2_0 : 0 ≤ m2 := by
    by_contra hlt
    have : -l1 < 0 ∧ -l2 < 0 ∧ -l3 < 0 := by
      exact ⟨by linarith [le_max_left (-l1) (max (-l2) (-l3))],
        by linarith [le_trans (le_max_left (-l2) (-l3)) (le_max_right (-l1) _)],
        by linarith [le_trans (le_max_right (-l2) (-l3)) (le_max_right (-l1) _)]⟩
    linarith
  have hm1_half : m1 ≤ 1 / 2 := max_le hl1_le (max_le hl2_le hl3_le)
  have hm2_half : m2 ≤ 1 / 2 := max_le hnl1_le (max_le hnl2_le hnl3_le)
  have hm12 : m1 ≤ 2 * m2 := by
    have h1 : -l1 ≤ m2 := le_max_left _ _
    have h2 : -l2 ≤ m2 := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : -l3 ≤ m2 := le_trans (le_max_right _ _) (le_max_right _ _)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hm21 : m2 ≤ 2 * m1 := by
    have h1 : l1 ≤ m1 := le_max_left _ _
    have h2 : l2 ≤ m1 := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : l3 ≤ m1 := le_trans (le_max_right _ _) (le_max_right _ _)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hnorm_id : ‖w‖ ^ 2 = (4 / 3 : ℝ) * (m1 ^ 2 - m1 * m2 + m2 ^ 2) := by
    have hlsq : l1 ^ 2 + l2 ^ 2 + l3 ^ 2 = (3 / 2 : ℝ) * ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [l1, l2, l3]
      ring_nf
      rw [hsq3]
      ring
    have hmsq : l1 ^ 2 + l2 ^ 2 + l3 ^ 2 = 2 * (m1 ^ 2 - m1 * m2 + m2 ^ 2) := by
      rcases le_total l1 l2 with h12 | h21
      · rcases le_total l2 l3 with h23 | h32
        · have hm1e : m1 = l3 := le_antisymm (max_le (le_trans h12 h23) (max_le h23 le_rfl))
            (le_trans (le_max_right _ _) (le_max_right _ _))
          have hm2e : m2 = -l1 := le_antisymm
            (max_le le_rfl (max_le (by linarith) (by linarith))) (le_max_left _ _)
          rw [hm1e, hm2e, show l2 = -l1 - l3 by linarith]; ring
        · rcases le_total l1 l3 with h13 | h31
          · have hm1e : m1 = l2 := le_antisymm (max_le h12 (max_le le_rfl h32))
              (le_trans (le_max_left _ _) (le_max_right _ _))
            have hm2e : m2 = -l1 := le_antisymm
              (max_le le_rfl (max_le (by linarith) (by linarith))) (le_max_left _ _)
            rw [hm1e, hm2e, show l3 = -l1 - l2 by linarith]; ring
          · have hm1e : m1 = l2 := le_antisymm (max_le h12 (max_le le_rfl h32))
              (le_trans (le_max_left _ _) (le_max_right _ _))
            have hm2e : m2 = -l3 := le_antisymm
              (max_le (by linarith) (max_le (by linarith) le_rfl))
              (le_trans (le_max_right _ _) (le_max_right _ _))
            rw [hm1e, hm2e, show l1 = -l2 - l3 by linarith]; ring
      · rcases le_total l1 l3 with h13 | h31
        · have hm1e : m1 = l3 := le_antisymm (max_le h13 (max_le (le_trans h21 h13) le_rfl))
            (le_trans (le_max_right _ _) (le_max_right _ _))
          have hm2e : m2 = -l2 := le_antisymm
            (max_le (by linarith) (max_le le_rfl (by linarith)))
            (le_trans (le_max_left _ _) (le_max_right _ _))
          rw [hm1e, hm2e, show l1 = -l2 - l3 by linarith]; ring
        · rcases le_total l2 l3 with h23 | h32
          · have hm1e : m1 = l1 := le_antisymm (max_le le_rfl (max_le h21 h31))
              (le_max_left _ _)
            have hm2e : m2 = -l2 := le_antisymm
              (max_le (by linarith) (max_le le_rfl (by linarith)))
              (le_trans (le_max_left _ _) (le_max_right _ _))
            rw [hm1e, hm2e, show l3 = -l1 - l2 by linarith]; ring
          · have hm1e : m1 = l1 := le_antisymm (max_le le_rfl (max_le h21 h31))
              (le_max_left _ _)
            have hm2e : m2 = -l3 := le_antisymm
              (max_le (by linarith) (max_le (by linarith) le_rfl))
              (le_trans (le_max_right _ _) (le_max_right _ _))
            rw [hm1e, hm2e, show l2 = -l1 - l3 by linarith]; ring
    linarith only [hlsq, hmsq]
  have hs_ex : ∃ s1 s2 : ℤ, (3 : ℤ) ∣ (s1 + s2 - 1) ∧
      ‖w - ((s1 : ℂ) + (s2 : ℂ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * m1 := by
    rcases le_total l1 (max l2 l3) with h1 | h1
    · rcases le_total l2 l3 with h2 | h2
      · have hm1e : m1 = l3 := by dsimp [m1]; rw [max_eq_right h1, max_eq_right h2]
        exact ⟨-1, -1, ⟨-1, by norm_num⟩, by rw [hm1e, hd3]⟩
      · have hm1e : m1 = l2 := by dsimp [m1]; rw [max_eq_right h1, max_eq_left h2]
        exact ⟨0, 1, ⟨0, by norm_num⟩, by rw [hm1e, hd2]⟩
    · have hm1e : m1 = l1 := by dsimp [m1]; rw [max_eq_left h1]
      exact ⟨1, 0, ⟨0, by norm_num⟩, by rw [hm1e, hd1]⟩
  have ht_ex : ∃ t1 t2 : ℤ, (3 : ℤ) ∣ (t1 + t2 + 1) ∧
      ‖w - ((t1 : ℂ) + (t2 : ℂ) * omegaC)‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * m2 := by
    rcases le_total (-l1) (max (-l2) (-l3)) with h1 | h1
    · rcases le_total (-l2) (-l3) with h2 | h2
      · have hm2e : m2 = -l3 := by dsimp [m2]; rw [max_eq_right h1, max_eq_right h2]
        exact ⟨1, 1, ⟨1, by norm_num⟩, by rw [hm2e, hdn3]⟩
      · have hm2e : m2 = -l2 := by dsimp [m2]; rw [max_eq_right h1, max_eq_left h2]
        exact ⟨0, -1, ⟨0, by norm_num⟩, by rw [hm2e, hdn2]⟩
    · have hm2e : m2 = -l1 := by dsimp [m2]; rw [max_eq_left h1]
      exact ⟨-1, 0, ⟨0, by norm_num⟩, by rw [hm2e, hdn1]⟩
  exact ⟨m1, m2, ⟨hm1_0, hm1_half⟩, ⟨hm2_0, hm2_half⟩, ⟨hm12, hm21⟩, hnorm_id, hs_ex, ht_ex⟩

private lemma e6_dist_sq_eq (x : EuclideanSpace ℝ (Fin 6))
    (c0 d0 c1 d1 c2 d2 : ℤ)
    (hc : (3 : ℤ) ∣ (c0 + d0 + c1 + d1 + c2 + d2)) :
    let y : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![
      (c0 : ℝ) - (d0 : ℝ) / 2, Real.sqrt 3 / 2 * (d0 : ℝ),
      (c1 : ℝ) - (d1 : ℝ) / 2, Real.sqrt 3 / 2 * (d1 : ℝ),
      (c2 : ℝ) - (d2 : ℝ) / 2, Real.sqrt 3 / 2 * (d2 : ℝ)]
    y ∈ E6DualLattice ∧
      ‖x - y‖ ^ 2 =
        ‖(⟨x.ofLp 0, x.ofLp 1⟩ : ℂ) - ((c0 : ℂ) + (d0 : ℂ) * omegaC)‖ ^ 2 +
        ‖(⟨x.ofLp 2, x.ofLp 3⟩ : ℂ) - ((c1 : ℂ) + (d1 : ℂ) * omegaC)‖ ^ 2 +
        ‖(⟨x.ofLp 4, x.ofLp 5⟩ : ℂ) - ((c2 : ℂ) + (d2 : ℂ) * omegaC)‖ ^ 2 := by
  intro y
  refine ⟨⟨c0, d0, c1, d1, c2, d2, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [y, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, omegaC]
  ring

private lemma e6_voronoi_le_of_not_mod_one {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ voronoiCell E6DualLattice)
    {a0 b0 a1 b1 a2 b2 : ℤ}
    (hw0 : (⟨x.ofLp 0, x.ofLp 1⟩ : ℂ) - ((a0 : ℂ) + (b0 : ℂ) * omegaC) ∈ hexCell)
    (hw1 : (⟨x.ofLp 2, x.ofLp 3⟩ : ℂ) - ((a1 : ℂ) + (b1 : ℂ) * omegaC) ∈ hexCell)
    (hw2 : (⟨x.ofLp 4, x.ofLp 5⟩ : ℂ) - ((a2 : ℂ) + (b2 : ℂ) * omegaC) ∈ hexCell)
    (hmod : (a0 + b0 + a1 + b1 + a2 + b2) % 3 ≠ 1) :
    ‖x‖ ^ 2 ≤ 1 := by
  set S : ℤ := a0 + b0 + a1 + b1 + a2 + b2
  have hcases : S % 3 = 0 ∨ S % 3 = 2 := by omega
  rcases hcases with h0 | h2
  · have hd : (3 : ℤ) ∣ S := Int.dvd_of_emod_eq_zero h0
    obtain ⟨hy, hdist⟩ := e6_dist_sq_eq x a0 b0 a1 b1 a2 b2 hd
    have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx _ hy) 2
    have h0le := hexCell_norm_sq_le_local hw0
    have h1le := hexCell_norm_sq_le_local hw1
    have h2le := hexCell_norm_sq_le_local hw2
    linarith
  · have hdS : (3 : ℤ) ∣ S + 1 := Int.dvd_of_emod_eq_zero (by omega)
    set w0 : ℂ := (⟨x.ofLp 0, x.ofLp 1⟩ : ℂ) - ((a0 : ℂ) + (b0 : ℂ) * omegaC)
    set w1 : ℂ := (⟨x.ofLp 2, x.ofLp 3⟩ : ℂ) - ((a1 : ℂ) + (b1 : ℂ) * omegaC)
    set w2 : ℂ := (⟨x.ofLp 4, x.ofLp 5⟩ : ℂ) - ((a2 : ℂ) + (b2 : ℂ) * omegaC)
    obtain ⟨m1_0, m2_0, hm1_0, hm2_0, h12_0, hd0_id, ⟨s1_0, s2_0, hs0_dvd, hs0_eq⟩,
      ⟨t1_0, t2_0, ht0_dvd, ht0_eq⟩⟩ := e6_hex_slot_params hw0
    obtain ⟨m1_1, m2_1, hm1_1, hm2_1, h12_1, hd1_id, ⟨s1_1, s2_1, hs1_dvd, hs1_eq⟩,
      ⟨t1_1, t2_1, ht1_dvd, ht1_eq⟩⟩ := e6_hex_slot_params hw1
    obtain ⟨m1_2, m2_2, hm1_2, hm2_2, h12_2, hd2_id, ⟨s1_2, s2_2, hs2_dvd, hs2_eq⟩,
      ⟨t1_2, t2_2, ht2_dvd, ht2_eq⟩⟩ := e6_hex_slot_params hw2
    have hcore := e6_covering_core m1_0 m1_1 m1_2 m2_0 m2_1 m2_2
      ⟨hm1_0, hm1_1, hm1_2⟩ ⟨hm2_0, hm2_1, hm2_2⟩ ⟨h12_0, h12_1, h12_2⟩
    have hsub_eq : ∀ (z : ℂ) (a b u v : ℤ),
        z - (((a + u : ℤ) : ℂ) + ((b + v : ℤ) : ℂ) * omegaC) =
          (z - ((a : ℂ) + (b : ℂ) * omegaC)) - ((u : ℂ) + (v : ℂ) * omegaC) := fun z a b u v => by
      push_cast; ring
    rcases hcore with hA | hB
    · have hA' : ‖w0‖ ^ 2 + ‖w1‖ ^ 2 + ‖w2‖ ^ 2 ≤ 2 * max m1_0 (max m1_1 m1_2) := by
        rw [hd0_id, hd1_id, hd2_id]; exact hA
      rcases le_total m1_0 (max m1_1 m1_2) with h012 | h012
      · rcases le_total m1_1 m1_2 with h12 | h12
        · have hmax : max m1_0 (max m1_1 m1_2) = m1_2 := by
            rw [max_eq_right h012, max_eq_right h12]
          have hdvd : (3 : ℤ) ∣ a0 + b0 + a1 + b1 + (a2 + s1_2) + (b2 + s2_2) := by
            convert dvd_add hdS hs2_dvd using 1; dsimp [S]; ring
          obtain ⟨hy, hdist⟩ := e6_dist_sq_eq x a0 b0 a1 b1 (a2 + s1_2) (b2 + s2_2) hdvd
          have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx _ hy) 2
          rw [show (a0 : ℤ) = a0 + 0 by ring, show (b0 : ℤ) = b0 + 0 by ring,
            show (a1 : ℤ) = a1 + 0 by ring, show (b1 : ℤ) = b1 + 0 by ring,
            hsub_eq _ a0 b0 0 0, hsub_eq _ a1 b1 0 0, hsub_eq _ a2 b2 s1_2 s2_2] at hdist
          simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hdist
          rw [hs2_eq] at hdist
          linarith
        · have hmax : max m1_0 (max m1_1 m1_2) = m1_1 := by
            rw [max_eq_right h012, max_eq_left h12]
          have hdvd : (3 : ℤ) ∣ a0 + b0 + (a1 + s1_1) + (b1 + s2_1) + a2 + b2 := by
            convert dvd_add hdS hs1_dvd using 1; dsimp [S]; ring
          obtain ⟨hy, hdist⟩ := e6_dist_sq_eq x a0 b0 (a1 + s1_1) (b1 + s2_1) a2 b2 hdvd
          have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx _ hy) 2
          rw [show (a0 : ℤ) = a0 + 0 by ring, show (b0 : ℤ) = b0 + 0 by ring,
            show (a2 : ℤ) = a2 + 0 by ring, show (b2 : ℤ) = b2 + 0 by ring,
            hsub_eq _ a0 b0 0 0, hsub_eq _ a1 b1 s1_1 s2_1, hsub_eq _ a2 b2 0 0] at hdist
          simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hdist
          rw [hs1_eq] at hdist
          linarith
      · have hmax : max m1_0 (max m1_1 m1_2) = m1_0 := max_eq_left h012
        have hdvd : (3 : ℤ) ∣ (a0 + s1_0) + (b0 + s2_0) + a1 + b1 + a2 + b2 := by
          convert dvd_add hdS hs0_dvd using 1; dsimp [S]; ring
        obtain ⟨hy, hdist⟩ := e6_dist_sq_eq x (a0 + s1_0) (b0 + s2_0) a1 b1 a2 b2 hdvd
        have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx _ hy) 2
        rw [show (a1 : ℤ) = a1 + 0 by ring, show (b1 : ℤ) = b1 + 0 by ring,
          show (a2 : ℤ) = a2 + 0 by ring, show (b2 : ℤ) = b2 + 0 by ring,
          hsub_eq _ a0 b0 s1_0 s2_0, hsub_eq _ a1 b1 0 0, hsub_eq _ a2 b2 0 0] at hdist
        simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hdist
        rw [hs0_eq] at hdist
        linarith
    · have hB' : ‖w0‖ ^ 2 + ‖w1‖ ^ 2 + ‖w2‖ ^ 2 + 1 ≤
          2 * max (m2_0 + m2_1) (max (m2_0 + m2_2) (m2_1 + m2_2)) := by
        rw [hd0_id, hd1_id, hd2_id]; exact hB
      rcases le_total (m2_0 + m2_1) (max (m2_0 + m2_2) (m2_1 + m2_2)) with h01 | h01
      · rcases le_total (m2_0 + m2_2) (m2_1 + m2_2) with h02 | h02
        · have hmax : max (m2_0 + m2_1) (max (m2_0 + m2_2) (m2_1 + m2_2)) = m2_1 + m2_2 := by
            rw [max_eq_right h01, max_eq_right h02]
          have hdvd : (3 : ℤ) ∣ a0 + b0 + (a1 + t1_1) + (b1 + t2_1) + (a2 + t1_2) + (b2 + t2_2) := by
            have h3 : (3 : ℤ) ∣ (S + 1) + (t1_1 + t2_1 + 1) + (t1_2 + t2_2 + 1) - 3 :=
              dvd_sub (dvd_add (dvd_add hdS ht1_dvd) ht2_dvd) (dvd_refl 3)
            convert h3 using 1; dsimp [S]; ring
          obtain ⟨hy, hdist⟩ := e6_dist_sq_eq x a0 b0 (a1 + t1_1) (b1 + t2_1) (a2 + t1_2) (b2 + t2_2) hdvd
          have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx _ hy) 2
          rw [show (a0 : ℤ) = a0 + 0 by ring, show (b0 : ℤ) = b0 + 0 by ring,
            hsub_eq _ a0 b0 0 0, hsub_eq _ a1 b1 t1_1 t2_1, hsub_eq _ a2 b2 t1_2 t2_2] at hdist
          simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hdist
          rw [ht1_eq, ht2_eq] at hdist
          linarith
        · have hmax : max (m2_0 + m2_1) (max (m2_0 + m2_2) (m2_1 + m2_2)) = m2_0 + m2_2 := by
            rw [max_eq_right h01, max_eq_left h02]
          have hdvd : (3 : ℤ) ∣ (a0 + t1_0) + (b0 + t2_0) + a1 + b1 + (a2 + t1_2) + (b2 + t2_2) := by
            have h3 : (3 : ℤ) ∣ (S + 1) + (t1_0 + t2_0 + 1) + (t1_2 + t2_2 + 1) - 3 :=
              dvd_sub (dvd_add (dvd_add hdS ht0_dvd) ht2_dvd) (dvd_refl 3)
            convert h3 using 1; dsimp [S]; ring
          obtain ⟨hy, hdist⟩ := e6_dist_sq_eq x (a0 + t1_0) (b0 + t2_0) a1 b1 (a2 + t1_2) (b2 + t2_2) hdvd
          have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx _ hy) 2
          rw [show (a1 : ℤ) = a1 + 0 by ring, show (b1 : ℤ) = b1 + 0 by ring,
            hsub_eq _ a0 b0 t1_0 t2_0, hsub_eq _ a1 b1 0 0, hsub_eq _ a2 b2 t1_2 t2_2] at hdist
          simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hdist
          rw [ht0_eq, ht2_eq] at hdist
          linarith
      · have hmax : max (m2_0 + m2_1) (max (m2_0 + m2_2) (m2_1 + m2_2)) = m2_0 + m2_1 :=
          max_eq_left h01
        have hdvd : (3 : ℤ) ∣ (a0 + t1_0) + (b0 + t2_0) + (a1 + t1_1) + (b1 + t2_1) + a2 + b2 := by
          have h3 : (3 : ℤ) ∣ (S + 1) + (t1_0 + t2_0 + 1) + (t1_1 + t2_1 + 1) - 3 :=
            dvd_sub (dvd_add (dvd_add hdS ht0_dvd) ht1_dvd) (dvd_refl 3)
          convert h3 using 1; dsimp [S]; ring
        obtain ⟨hy, hdist⟩ := e6_dist_sq_eq x (a0 + t1_0) (b0 + t2_0) (a1 + t1_1) (b1 + t2_1) a2 b2 hdvd
        have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx _ hy) 2
        rw [show (a2 : ℤ) = a2 + 0 by ring, show (b2 : ℤ) = b2 + 0 by ring,
          hsub_eq _ a0 b0 t1_0 t2_0, hsub_eq _ a1 b1 t1_1 t2_1, hsub_eq _ a2 b2 0 0] at hdist
        simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hdist
        rw [ht0_eq, ht1_eq] at hdist
        linarith

private lemma e6_coveringRadius : coveringRadius E6DualLattice = 1 := by
  refine coveringRadius_eq_one e6_isFullLattice ?_ ?_
  · let x0 : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1, 0, 0, 0, 0, 0]
    refine ⟨x0, ?_, ?_⟩
    · rw [voronoiCell_mem_iff_inner]
      rintro b ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, hd⟩
      have hnsq := e6_norm_sq_formula h0 h1 h2 h3 h4 h5
      have hinner : inner ℝ x0 b = (a0 : ℝ) - (b0 : ℝ) / 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_six]
        simp [x0, h0]
      have hnn : ∀ a b : ℤ, 0 ≤ a ^ 2 - a * b + b ^ 2 := fun a b => by
        have : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
        nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
      have hpos : 0 < (a0 - 1) ^ 2 - (a0 - 1) * b0 + b0 ^ 2 +
          (a1 ^ 2 - a1 * b1 + b1 ^ 2) + (a2 ^ 2 - a2 * b2 + b2 ^ 2) := by
        by_contra hle
        have hz : (a0 - 1) ^ 2 - (a0 - 1) * b0 + b0 ^ 2 +
            (a1 ^ 2 - a1 * b1 + b1 ^ 2) + (a2 ^ 2 - a2 * b2 + b2 ^ 2) = 0 := by
          linarith [hnn (a0 - 1) b0, hnn a1 b1, hnn a2 b2]
        have hz0 : (a0 - 1) ^ 2 - (a0 - 1) * b0 + b0 ^ 2 = 0 := by
          linarith [hnn (a0 - 1) b0, hnn a1 b1, hnn a2 b2]
        have hz1 : a1 ^ 2 - a1 * b1 + b1 ^ 2 = 0 := by
          linarith [hnn (a0 - 1) b0, hnn a1 b1, hnn a2 b2]
        have hz2 : a2 ^ 2 - a2 * b2 + b2 ^ 2 = 0 := by
          linarith [hnn (a0 - 1) b0, hnn a1 b1, hnn a2 b2]
        have hzero : ∀ a b : ℤ, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := fun a b hab => by
          have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
          have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * a - b)])
          subst hb
          exact ⟨sq_eq_zero_iff.mp (by linarith), rfl⟩
        rcases hzero (a0 - 1) b0 hz0 with ⟨ha0, rfl⟩
        rcases hzero a1 b1 hz1 with ⟨rfl, rfl⟩
        rcases hzero a2 b2 hz2 with ⟨rfl, rfl⟩
        rcases hd with ⟨q, hq⟩
        omega
      have hge1 : (1 : ℝ) ≤ (((a0 - 1) ^ 2 - (a0 - 1) * b0 + b0 ^ 2 +
          (a1 ^ 2 - a1 * b1 + b1 ^ 2) + (a2 ^ 2 - a2 * b2 + b2 ^ 2) : ℤ) : ℝ) := by
        exact_mod_cast hpos
      rw [hnsq, hinner]
      push_cast at hge1 ⊢
      linarith
    · rw [← sq_eq_sq₀ (norm_nonneg x0) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
      norm_num [x0]
  · intro x hx
    obtain ⟨a0, b0, hw0⟩ := exists_eisenstein_hexCell ⟨x.ofLp 0, x.ofLp 1⟩
    obtain ⟨a1, b1, hw1⟩ := exists_eisenstein_hexCell ⟨x.ofLp 2, x.ofLp 3⟩
    obtain ⟨a2, b2, hw2⟩ := exists_eisenstein_hexCell ⟨x.ofLp 4, x.ofLp 5⟩
    by_cases hmod : (a0 + b0 + a1 + b1 + a2 + b2) % 3 = 1
    · have hneg_hex : ∀ z : ℂ, z ∈ hexCell → -z ∈ hexCell := fun z hz c d => by
        have := hz (-c) (-d)
        rw [← norm_neg (-z), ← norm_neg (-z - _)]
        convert this using 2
        · ring
        · push_cast; ring
      have hw0' : (⟨(-x).ofLp 0, (-x).ofLp 1⟩ : ℂ) - (((-a0 : ℤ) : ℂ) + ((-b0 : ℤ) : ℂ) * omegaC) ∈ hexCell := by
        have h := hneg_hex _ hw0
        convert h using 1
        apply Complex.ext <;> simp [omegaC] <;> ring
      have hw1' : (⟨(-x).ofLp 2, (-x).ofLp 3⟩ : ℂ) - (((-a1 : ℤ) : ℂ) + ((-b1 : ℤ) : ℂ) * omegaC) ∈ hexCell := by
        have h := hneg_hex _ hw1
        convert h using 1
        apply Complex.ext <;> simp [omegaC] <;> ring
      have hw2' : (⟨(-x).ofLp 4, (-x).ofLp 5⟩ : ℂ) - (((-a2 : ℤ) : ℂ) + ((-b2 : ℤ) : ℂ) * omegaC) ∈ hexCell := by
        have h := hneg_hex _ hw2
        convert h using 1
        apply Complex.ext <;> simp [omegaC] <;> ring
      have hmod' : (-a0 + -b0 + -a1 + -b1 + -a2 + -b2) % 3 ≠ 1 := by omega
      have hnx := e6_voronoi_le_of_not_mod_one (voronoiCell_neg_mem hx) hw0' hw1' hw2' hmod'
      simpa [norm_neg] using hnx
    · exact e6_voronoi_le_of_not_mod_one hx hw0 hw1 hw2 hmod

/-! ### `E₈` Lattice Helpers -/

private noncomputable def M8 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![2, -1,  0,  0,  0,  0,  0, 1/2;
     0,  1, -1,  0,  0,  0,  0, 1/2;
     0,  0,  1, -1,  0,  0,  0, 1/2;
     0,  0,  0,  1, -1,  0,  0, 1/2;
     0,  0,  0,  0,  1, -1,  0, 1/2;
     0,  0,  0,  0,  0,  1, -1, 1/2;
     0,  0,  0,  0,  0,  0,  1, 1/2;
     0,  0,  0,  0,  0,  0,  0, 1/2]

private noncomputable def N8 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2, -7/2;
       0,   1,   1,   1,   1,   1,   1, -6;
       0,   0,   1,   1,   1,   1,   1, -5;
       0,   0,   0,   1,   1,   1,   1, -4;
       0,   0,   0,   0,   1,   1,   1, -3;
       0,   0,   0,   0,   0,   1,   1, -2;
       0,   0,   0,   0,   0,   0,   1, -1;
       0,   0,   0,   0,   0,   0,   0,  2]

private lemma hM8N8 : M8 * N8 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M8, N8, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

private lemma hN8M8 : N8 * M8 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M8, N8, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

private lemma hM8_det : M8.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [M8, Fin.prod_univ_eight]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [M8]

private noncomputable def e8_basis : Module.Basis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8)) :=
  (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.map (matrixLinearEquiv M8 N8 hM8N8 hN8M8)

private lemma e8_basis_apply (j : Fin 8) :
    e8_basis j = WithLp.toLp 2 (fun i => M8 i j) := by
  ext i
  simp [e8_basis, matrixLinearEquiv, EuclideanSpace.basisFun_apply]

private lemma e8_hspan :
    (E8Lattice : Set (EuclideanSpace ℝ (Fin 8))) =
      (Submodule.span ℤ
        (Set.range ((EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.map (matrixLinearEquiv M8 N8 hM8N8 hN8M8))) :
        Set (EuclideanSpace ℝ (Fin 8))) := by
  change (E8Lattice : Set (EuclideanSpace ℝ (Fin 8))) =
    (Submodule.span ℤ (Set.range e8_basis) : Set (EuclideanSpace ℝ (Fin 8)))
  refine span_eq_of_mem_of_exists_coords E8Lattice e8_basis ?_ ?_
  · intro j
    fin_cases j
    · refine ⟨Or.inl (fun i => ⟨![2, 0, 0, 0, 0, 0, 0, 0] i, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨1, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]⟩⟩
    · refine ⟨Or.inl (fun i => ⟨![-1, 1, 0, 0, 0, 0, 0, 0] i, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨0, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]⟩⟩
    · refine ⟨Or.inl (fun i => ⟨![0, -1, 1, 0, 0, 0, 0, 0] i, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨0, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]⟩⟩
    · refine ⟨Or.inl (fun i => ⟨![0, 0, -1, 1, 0, 0, 0, 0] i, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨0, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]⟩⟩
    · refine ⟨Or.inl (fun i => ⟨![0, 0, 0, -1, 1, 0, 0, 0] i, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨0, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]⟩⟩
    · refine ⟨Or.inl (fun i => ⟨![0, 0, 0, 0, -1, 1, 0, 0] i, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨0, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]⟩⟩
    · refine ⟨Or.inl (fun i => ⟨![0, 0, 0, 0, 0, -1, 1, 0] i, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨0, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]⟩⟩
    · refine ⟨Or.inr (fun i => ⟨0, by fin_cases i <;> simp [e8_basis_apply, M8]⟩),
        ⟨2, by rw [Fin.sum_univ_eight]; simp [e8_basis_apply, M8]; norm_num⟩⟩
  · rintro x ⟨hx, m, hm⟩
    rw [Fin.sum_univ_eight] at hm
    rcases hx with hx | hx
    · choose k hk using hx
      have hk0 : (k 0 : ℝ) = 2 * (m : ℝ) - k 1 - k 2 - k 3 - k 4 - k 5 - k 6 - k 7 := by
        rw [← hk 0, ← hk 1, ← hk 2, ← hk 3, ← hk 4, ← hk 5, ← hk 6, ← hk 7]; linarith
      refine ⟨![m - 4 * k 7,
        k 1 + k 2 + k 3 + k 4 + k 5 + k 6 - 6 * k 7,
        k 2 + k 3 + k 4 + k 5 + k 6 - 5 * k 7,
        k 3 + k 4 + k 5 + k 6 - 4 * k 7,
        k 4 + k 5 + k 6 - 3 * k 7,
        k 5 + k 6 - 2 * k 7,
        k 6 - k 7,
        2 * k 7], ?_⟩
      ext i
      fin_cases i <;>
        simp [e8_basis_apply, M8, Fin.sum_univ_eight, hk, hk0] <;> ring
    · choose k hk using hx
      have hk0 : (k 0 : ℝ) = 2 * (m : ℝ) - 4 - k 1 - k 2 - k 3 - k 4 - k 5 - k 6 - k 7 := by
        rw [hk 0, hk 1, hk 2, hk 3, hk 4, hk 5, hk 6, hk 7] at hm
        linarith
      refine ⟨![m - 4 * k 7 - 2,
        k 1 + k 2 + k 3 + k 4 + k 5 + k 6 - 6 * k 7,
        k 2 + k 3 + k 4 + k 5 + k 6 - 5 * k 7,
        k 3 + k 4 + k 5 + k 6 - 4 * k 7,
        k 4 + k 5 + k 6 - 3 * k 7,
        k 5 + k 6 - 2 * k 7,
        k 6 - k 7,
        2 * k 7 + 1], ?_⟩
      ext i
      fin_cases i <;>
        simp [e8_basis_apply, M8, Fin.sum_univ_eight, hk, hk0] <;> ring

private lemma e8_isFullLattice : IsFullLattice 8 E8Lattice := ⟨e8_basis, e8_hspan⟩

private lemma e8_covolume : ZLattice.covolume E8Lattice.toIntSubmodule = 1 := by
  rw [covolume_of_matrixBasis E8Lattice M8 N8 hM8N8 hN8M8 e8_hspan, hM8_det]
  norm_num

private noncomputable def omega8Fun (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    (-x.ofLp 0 - x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2,
    ( x.ofLp 0 - x.ofLp 1 + x.ofLp 2 - x.ofLp 3) / 2,
    ( x.ofLp 0 - x.ofLp 1 - x.ofLp 2 + x.ofLp 3) / 2,
    ( x.ofLp 0 + x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2,
    (-x.ofLp 4 - x.ofLp 5 - x.ofLp 6 - x.ofLp 7) / 2,
    ( x.ofLp 4 - x.ofLp 5 + x.ofLp 6 - x.ofLp 7) / 2,
    ( x.ofLp 4 - x.ofLp 5 - x.ofLp 6 + x.ofLp 7) / 2,
    ( x.ofLp 4 + x.ofLp 5 - x.ofLp 6 - x.ofLp 7) / 2
  ]

private lemma omega8Fun_quad (x : EuclideanSpace ℝ (Fin 8)) :
    omega8Fun (omega8Fun x) + omega8Fun x + x = 0 := by
  ext i
  fin_cases i <;> simp [omega8Fun] <;> ring

private noncomputable def omega8 : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toLinearEquiv :=
    { toFun := omega8Fun
      invFun := fun x => omega8Fun (omega8Fun x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [omega8Fun] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [omega8Fun] <;> ring
      left_inv := fun x => by
        have h1 := omega8Fun_quad x
        have h2 := omega8Fun_quad (omega8Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith
      right_inv := fun x => by
        have h1 := omega8Fun_quad x
        have h2 := omega8Fun_quad (omega8Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith }
  norm_map' := fun x => by
    change ‖omega8Fun x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (omega8Fun x).ofLp 0 = (-x.ofLp 0 - x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2 := rfl
    have h1 : (omega8Fun x).ofLp 1 = ( x.ofLp 0 - x.ofLp 1 + x.ofLp 2 - x.ofLp 3) / 2 := rfl
    have h2 : (omega8Fun x).ofLp 2 = ( x.ofLp 0 - x.ofLp 1 - x.ofLp 2 + x.ofLp 3) / 2 := rfl
    have h3 : (omega8Fun x).ofLp 3 = ( x.ofLp 0 + x.ofLp 1 - x.ofLp 2 - x.ofLp 3) / 2 := rfl
    have h4 : (omega8Fun x).ofLp 4 = (-x.ofLp 4 - x.ofLp 5 - x.ofLp 6 - x.ofLp 7) / 2 := rfl
    have h5 : (omega8Fun x).ofLp 5 = ( x.ofLp 4 - x.ofLp 5 + x.ofLp 6 - x.ofLp 7) / 2 := rfl
    have h6 : (omega8Fun x).ofLp 6 = ( x.ofLp 4 - x.ofLp 5 - x.ofLp 6 + x.ofLp 7) / 2 := rfl
    have h7 : (omega8Fun x).ofLp 7 = ( x.ofLp 4 + x.ofLp 5 - x.ofLp 6 - x.ofLp 7) / 2 := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    ring

private lemma e8_isEisenstein : IsEisensteinLattice E8Lattice omega8 := by
  refine ⟨e8_isFullLattice, fun x => omega8Fun_quad x, fun x hx => ?_⟩
  rcases hx with ⟨hx, m, hm⟩
  rw [Fin.sum_univ_eight] at hm
  have hparity_block : ∀ (k : Fin 8 → ℤ) (m0 : ℤ),
      k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 = 2 * m0 →
      (Even (k 0 + k 1 + k 2 + k 3) →
        ∃ m1 : ℤ, k 0 + k 1 + k 2 + k 3 = 2 * m1 ∧ k 4 + k 5 + k 6 + k 7 = 2 * (m0 - m1)) ∧
      (¬ Even (k 0 + k 1 + k 2 + k 3) →
        ∃ m1 : ℤ, k 0 + k 1 + k 2 + k 3 = 2 * m1 + 1 ∧
          k 4 + k 5 + k 6 + k 7 = 2 * (m0 - m1 - 1) + 1) := by
    intro k m0 hsum
    refine ⟨fun ⟨m1, hm1⟩ => ⟨m1, by omega, by omega⟩, fun hne => ?_⟩
    rcases Int.not_even_iff_odd.mp hne with ⟨m1, hm1⟩
    exact ⟨m1, by omega, by omega⟩
  rcases hx with hx | hx
  · choose k hk using hx
    have hsum : k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 = 2 * m := by
      have : ((k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        push_cast; rw [← hk 0, ← hk 1, ← hk 2, ← hk 3, ← hk 4, ← hk 5, ← hk 6, ← hk 7]; exact hm
      exact Int.cast_injective this
    by_cases he : Even (k 0 + k 1 + k 2 + k 3)
    · obtain ⟨m1, hs1, hs2⟩ := (hparity_block k m hsum).1 he
      let m2 : ℤ := m - m1
      have hk0r : (k 0 : ℝ) = 2 * (m1 : ℝ) - k 1 - k 2 - k 3 := by exact_mod_cast (by omega : k 0 = 2 * m1 - k 1 - k 2 - k 3)
      have hk4r : (k 4 : ℝ) = 2 * (m2 : ℝ) - k 5 - k 6 - k 7 := by exact_mod_cast (by omega : k 4 = 2 * m2 - k 5 - k 6 - k 7)
      refine ⟨Or.inl (fun i => ⟨![-m1, m1 - k 1 - k 3, m1 - k 1 - k 2, m1 - k 2 - k 3,
          -m2, m2 - k 5 - k 7, m2 - k 5 - k 6, m2 - k 6 - k 7] i, ?_⟩),
        ⟨m - k 1 - k 2 - k 3 - k 5 - k 6 - k 7, ?_⟩⟩
      · fin_cases i <;>
          simp [omega8, omega8Fun, hk, hk0r, hk4r] <;> ring
      · rw [Fin.sum_univ_eight]
        simp [omega8, omega8Fun, hk, hk0r, hk4r]
        dsimp [m2]; push_cast; ring
    · obtain ⟨m1, hs1, hs2⟩ := (hparity_block k m hsum).2 he
      let m2 : ℤ := m - m1 - 1
      have hk0r : (k 0 : ℝ) = 2 * (m1 : ℝ) + 1 - k 1 - k 2 - k 3 := by
        exact_mod_cast (by omega : k 0 = 2 * m1 + 1 - k 1 - k 2 - k 3)
      have hk4r : (k 4 : ℝ) = 2 * (m2 : ℝ) + 1 - k 5 - k 6 - k 7 := by
        exact_mod_cast (by omega : k 4 = 2 * m2 + 1 - k 5 - k 6 - k 7)
      refine ⟨Or.inr (fun i => ⟨![-m1 - 1, m1 - k 1 - k 3, m1 - k 1 - k 2, m1 - k 2 - k 3,
          -m2 - 1, m2 - k 5 - k 7, m2 - k 5 - k 6, m2 - k 6 - k 7] i, ?_⟩),
        ⟨m - k 1 - k 2 - k 3 - k 5 - k 6 - k 7, ?_⟩⟩
      · fin_cases i <;>
          simp [omega8, omega8Fun, hk, hk0r, hk4r] <;> ring
      · rw [Fin.sum_univ_eight]
        simp [omega8, omega8Fun, hk, hk0r, hk4r]
        dsimp [m2]; push_cast; ring
  · choose k hk using hx
    have hsum : k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 = 2 * (m - 2) := by
      have : ((k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 : ℤ) : ℝ) =
          ((2 * (m - 2) : ℤ) : ℝ) := by
        push_cast
        rw [hk 0, hk 1, hk 2, hk 3, hk 4, hk 5, hk 6, hk 7] at hm
        linarith
      exact Int.cast_injective this
    by_cases he : Even (k 0 + k 1 + k 2 + k 3)
    · obtain ⟨m1, hs1, hs2⟩ := (hparity_block k (m - 2) hsum).1 he
      let m2 : ℤ := (m - 2) - m1
      have hk0r : (k 0 : ℝ) = 2 * (m1 : ℝ) - k 1 - k 2 - k 3 := by
        exact_mod_cast (by omega : k 0 = 2 * m1 - k 1 - k 2 - k 3)
      have hk4r : (k 4 : ℝ) = 2 * (m2 : ℝ) - k 5 - k 6 - k 7 := by
        exact_mod_cast (by omega : k 4 = 2 * m2 - k 5 - k 6 - k 7)
      refine ⟨Or.inl (fun i => ⟨![-m1 - 1, m1 - k 1 - k 3, m1 - k 1 - k 2, m1 - k 2 - k 3,
          -m2 - 1, m2 - k 5 - k 7, m2 - k 5 - k 6, m2 - k 6 - k 7] i, ?_⟩),
        ⟨m - 3 - k 1 - k 2 - k 3 - k 5 - k 6 - k 7, ?_⟩⟩
      · fin_cases i <;>
          simp [omega8, omega8Fun, hk, hk0r, hk4r] <;> ring
      · rw [Fin.sum_univ_eight]
        simp [omega8, omega8Fun, hk, hk0r, hk4r]
        dsimp [m2]; push_cast; ring
    · obtain ⟨m1, hs1, hs2⟩ := (hparity_block k (m - 2) hsum).2 he
      let m2 : ℤ := (m - 2) - m1 - 1
      have hk0r : (k 0 : ℝ) = 2 * (m1 : ℝ) + 1 - k 1 - k 2 - k 3 := by
        exact_mod_cast (by omega : k 0 = 2 * m1 + 1 - k 1 - k 2 - k 3)
      have hk4r : (k 4 : ℝ) = 2 * (m2 : ℝ) + 1 - k 5 - k 6 - k 7 := by
        exact_mod_cast (by omega : k 4 = 2 * m2 + 1 - k 5 - k 6 - k 7)
      refine ⟨Or.inr (fun i => ⟨![-m1 - 2, m1 - k 1 - k 3, m1 - k 1 - k 2, m1 - k 2 - k 3,
          -m2 - 2, m2 - k 5 - k 7, m2 - k 5 - k 6, m2 - k 6 - k 7] i, ?_⟩),
        ⟨m - 3 - k 1 - k 2 - k 3 - k 5 - k 6 - k 7, ?_⟩⟩
      · fin_cases i <;>
          simp [omega8, omega8Fun, hk, hk0r, hk4r] <;> ring
      · rw [Fin.sum_univ_eight]
        simp [omega8, omega8Fun, hk, hk0r, hk4r]
        dsimp [m2]; push_cast; ring

private lemma e8_norm_sq_even_int {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ E8Lattice) (hv0 : v ≠ 0) :
    ∃ M : ℤ, 1 ≤ M ∧ ‖v‖ ^ 2 = ((2 * M : ℤ) : ℝ) := by
  rcases hv with ⟨hx, m, hm⟩
  rw [Fin.sum_univ_eight] at hm
  rcases hx with hx | hx
  · choose k hk using hx
    have hsum : k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 = 2 * m := by
      have : ((k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        push_cast; rw [← hk 0, ← hk 1, ← hk 2, ← hk 3, ← hk 4, ← hk 5, ← hk 6, ← hk 7]; exact hm
      exact Int.cast_injective this
    obtain ⟨q0, hq0⟩ := int_sq_sub_even (k 0)
    obtain ⟨q1, hq1⟩ := int_sq_sub_even (k 1)
    obtain ⟨q2, hq2⟩ := int_sq_sub_even (k 2)
    obtain ⟨q3, hq3⟩ := int_sq_sub_even (k 3)
    obtain ⟨q4, hq4⟩ := int_sq_sub_even (k 4)
    obtain ⟨q5, hq5⟩ := int_sq_sub_even (k 5)
    obtain ⟨q6, hq6⟩ := int_sq_sub_even (k 6)
    obtain ⟨q7, hq7⟩ := int_sq_sub_even (k 7)
    let M : ℤ := m + q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7
    have hsq_eq : ∑ i : Fin 8, k i ^ 2 = 2 * M := by
      rw [Fin.sum_univ_eight]
      dsimp [M]; omega
    have hpos : 0 < ∑ i : Fin 8, k i ^ 2 := by
      by_contra hle
      have h0 : ∑ i : Fin 8, k i ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ i : Fin 8, k i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        omega
      have hall : ∀ i : Fin 8, k i = 0 := fun i => by
        have hle_i : k i ^ 2 ≤ ∑ j : Fin 8, k j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
        have : k i ^ 2 = 0 := by linarith [sq_nonneg (k i)]
        exact sq_eq_zero_iff.mp this
      apply hv0
      ext i
      simp [hk i, hall i]
    refine ⟨M, by omega, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have hcast : ((2 * M : ℤ) : ℝ) = ∑ i : Fin 8, ((k i : ℝ) ^ 2) := by
      rw [← hsq_eq]; push_cast; rfl
    rw [hcast]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hk i, Real.norm_eq_abs, sq_abs]
  · choose k hk using hx
    obtain ⟨q0, hq0⟩ := int_sq_sub_even (k 0)
    obtain ⟨q1, hq1⟩ := int_sq_sub_even (k 1)
    obtain ⟨q2, hq2⟩ := int_sq_sub_even (k 2)
    obtain ⟨q3, hq3⟩ := int_sq_sub_even (k 3)
    obtain ⟨q4, hq4⟩ := int_sq_sub_even (k 4)
    obtain ⟨q5, hq5⟩ := int_sq_sub_even (k 5)
    obtain ⟨q6, hq6⟩ := int_sq_sub_even (k 6)
    obtain ⟨q7, hq7⟩ := int_sq_sub_even (k 7)
    let M : ℤ := 1 + (q0 + k 0) + (q1 + k 1) + (q2 + k 2) + (q3 + k 3) +
      (q4 + k 4) + (q5 + k 5) + (q6 + k 6) + (q7 + k 7)
    have hMpos : 1 ≤ M := by
      have hnn : ∀ a : ℤ, 0 ≤ a ^ 2 + a := fun a => by
        rcases Int.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> nlinarith
      have h0 : 0 ≤ q0 + k 0 := by linarith [hnn (k 0)]
      have h1 : 0 ≤ q1 + k 1 := by linarith [hnn (k 1)]
      have h2 : 0 ≤ q2 + k 2 := by linarith [hnn (k 2)]
      have h3 : 0 ≤ q3 + k 3 := by linarith [hnn (k 3)]
      have h4 : 0 ≤ q4 + k 4 := by linarith [hnn (k 4)]
      have h5 : 0 ≤ q5 + k 5 := by linarith [hnn (k 5)]
      have h6 : 0 ≤ q6 + k 6 := by linarith [hnn (k 6)]
      have h7 : 0 ≤ q7 + k 7 := by linarith [hnn (k 7)]
      dsimp [M]; omega
    refine ⟨M, hMpos, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    simp only [Real.norm_eq_abs, sq_abs, hk]
    have hqsum : ∑ i : Fin 8, (k i ^ 2 + k i) =
        2 * ((q0 + k 0) + (q1 + k 1) + (q2 + k 2) + (q3 + k 3) +
          (q4 + k 4) + (q5 + k 5) + (q6 + k 6) + (q7 + k 7)) := by
      rw [Fin.sum_univ_eight]; omega
    have hreal : (∑ i : Fin 8, ((k i : ℝ) ^ 2 + (k i : ℝ))) = ((2 * (M - 1) : ℤ) : ℝ) := by
      have hcast : ((∑ i : Fin 8, (k i ^ 2 + k i) : ℤ) : ℝ) = ((2 * (M - 1) : ℤ) : ℝ) := by
        congr 1; dsimp [M] at *; omega
      push_cast at hcast ⊢
      exact hcast
    rw [Fin.sum_univ_eight] at hreal
    have hexp : ∀ i : Fin 8, ((k i : ℝ) + 1 / 2) ^ 2 = (k i : ℝ) ^ 2 + (k i : ℝ) + 1 / 4 :=
      fun i => by ring
    simp only [hexp]
    push_cast at hreal ⊢
    linarith

private lemma e8_minNorm : minNorm E8Lattice = Real.sqrt 2 := by
  refine minNorm_eq_sqrt_two e8_isFullLattice ?_ ?_
  · intro v hv hv0
    obtain ⟨M, hM, hvsq⟩ := e8_norm_sq_even_int hv hv0
    rw [hvsq]
    have : (2 : ℤ) ≤ 2 * M := by omega
    exact_mod_cast this
  · refine ⟨WithLp.toLp 2 ![1, 1, 0, 0, 0, 0, 0, 0], ?_, ?_, ?_⟩
    · refine ⟨Or.inl (fun i => ⟨![1, 1, 0, 0, 0, 0, 0, 0] i, by fin_cases i <;> simp⟩),
        ⟨1, by rw [Fin.sum_univ_eight]; norm_num⟩⟩
    · intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v.ofLp 0) h0
      norm_num at this
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
      norm_num

private lemma e8_covering_core (a : Fin 8 → ℝ) (b1 b8 : ℝ)
    (hb1 : 0 ≤ b1) (hb8 : b8 ≤ 1 / 2) (hbounds : ∀ i, b1 ≤ a i ∧ a i ≤ b8) :
    (∑ i : Fin 8, a i ^ 2) + (1 - 2 * b8) ≤ 1 ∨
      2 + 2 * b1 - (∑ i : Fin 8, a i) + (∑ i : Fin 8, a i ^ 2) ≤ 1 := by
  have hb18 : b1 ≤ b8 := le_trans (hbounds 0).1 (hbounds 0).2
  by_cases hsum : b1 + b8 = 1
  · right
    have hb1_eq : b1 = 1 / 2 := by linarith
    have ha_eq : ∀ i, a i = 1 / 2 := fun i => by
      have hi := hbounds i
      linarith
    simp [ha_eq, hb1_eq]
    norm_num
  · have hlt : b1 + b8 < 1 := lt_of_le_of_ne (by linarith) hsum
    set α : ℝ := 1 - b1 - b8
    set β : ℝ := b1 + b8
    have hα : 0 < α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have hpt : ∀ i : Fin 8,
        α * a i ^ 2 + β * (a i ^ 2 - a i) ≤ α * b1 ^ 2 + β * (b1 ^ 2 - b1) := by
      intro i
      have hi := hbounds i
      have hid : (α * b1 ^ 2 + β * (b1 ^ 2 - b1)) - (α * a i ^ 2 + β * (a i ^ 2 - a i)) =
          (a i - b1) * (b8 - a i) := by
        dsimp [α, β]
        ring
      have hpos : 0 ≤ (a i - b1) * (b8 - a i) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hsum_le : ∑ i : Fin 8, (α * a i ^ 2 + β * (a i ^ 2 - a i)) ≤
        ∑ _i : Fin 8, (α * b1 ^ 2 + β * (b1 ^ 2 - b1)) :=
      Finset.sum_le_sum fun i _ => hpt i
    have hsum_lhs : ∑ i : Fin 8, (α * a i ^ 2 + β * (a i ^ 2 - a i)) =
        α * (∑ i : Fin 8, a i ^ 2) + β * ((∑ i : Fin 8, a i ^ 2) - (∑ i : Fin 8, a i)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_rhs : ∑ _i : Fin 8, (α * b1 ^ 2 + β * (b1 ^ 2 - b1)) =
        8 * (α * b1 ^ 2 + β * (b1 ^ 2 - b1)) := by
      simp; ring
    rw [hsum_lhs, hsum_rhs] at hsum_le
    set I1 : ℝ := (∑ i : Fin 8, a i ^ 2) + (1 - 2 * b8)
    set H1 : ℝ := 2 + 2 * b1 - (∑ i : Fin 8, a i) + (∑ i : Fin 8, a i ^ 2)
    have hid2 : α * (I1 - 1) + β * (H1 - 1) =
        (α * (∑ i : Fin 8, a i ^ 2) + β * ((∑ i : Fin 8, a i ^ 2) - (∑ i : Fin 8, a i))) -
          2 * α * b8 + β * (1 + 2 * b1) := by
      dsimp [I1, H1, α, β]
      ring
    have hid3 : 8 * (α * b1 ^ 2 + β * (b1 ^ 2 - b1)) - 2 * α * b8 + β * (1 + 2 * b1) =
        (b8 - b1) * (2 * (b8 - b1) - 1) := by
      dsimp [α, β]
      ring
    have hprod : (b8 - b1) * (2 * (b8 - b1) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hcomb : α * (I1 - 1) + β * (H1 - 1) ≤ 0 := by linarith
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    have h1 : 0 < α * (I1 - 1) := mul_pos hα (by linarith)
    have h2 : 0 ≤ β * (H1 - 1) := mul_nonneg hβ (by linarith)
    linarith

private lemma e8_coveringRadius : coveringRadius E8Lattice = 1 := by
  refine coveringRadius_eq_one e8_isFullLattice ?_ ?_
  · let x0 : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0]
    refine ⟨x0, ?_, ?_⟩
    · rw [voronoiCell_mem_iff_inner]
      rintro b ⟨hb, m, hm⟩
      rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight, Fin.sum_univ_eight]
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      norm_num [x0]
      rcases hb with hb | hb
      · choose k hk using hb
        rw [Fin.sum_univ_eight] at hm
        have hsum : k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 = 2 * m := by
          have : ((k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
            push_cast; rw [← hk 0, ← hk 1, ← hk 2, ← hk 3, ← hk 4, ← hk 5, ← hk 6, ← hk 7]; exact hm
          exact Int.cast_injective this
        have hne : (k 0 - 1) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 +
            k 4 ^ 2 + k 5 ^ 2 + k 6 ^ 2 + k 7 ^ 2 ≥ 1 := by
          by_contra hlt
          have hz : (k 0 - 1) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 +
              k 4 ^ 2 + k 5 ^ 2 + k 6 ^ 2 + k 7 ^ 2 = 0 := by
            nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3),
              sq_nonneg (k 4), sq_nonneg (k 5), sq_nonneg (k 6), sq_nonneg (k 7)]
          have h0 : k 0 - 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4), sq_nonneg (k 5), sq_nonneg (k 6), sq_nonneg (k 7)])
          have h1 : k 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4), sq_nonneg (k 5), sq_nonneg (k 6), sq_nonneg (k 7)])
          have h2 : k 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 3), sq_nonneg (k 4), sq_nonneg (k 5), sq_nonneg (k 6), sq_nonneg (k 7)])
          have h3 : k 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 4), sq_nonneg (k 5), sq_nonneg (k 6), sq_nonneg (k 7)])
          have h4 : k 4 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 5), sq_nonneg (k 6), sq_nonneg (k 7)])
          have h5 : k 5 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4), sq_nonneg (k 6), sq_nonneg (k 7)])
          have h6 : k 6 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4), sq_nonneg (k 5), sq_nonneg (k 7)])
          have h7 : k 7 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 0 - 1), sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4), sq_nonneg (k 5), sq_nonneg (k 6)])
          omega
        have hdiff : (1 : ℝ) ≤ ((k 0 - 1) ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 +
            k 4 ^ 2 + k 5 ^ 2 + k 6 ^ 2 + k 7 ^ 2 : ℤ) := by exact_mod_cast hne
        simp only [hk]
        push_cast at hdiff
        linarith
      · choose k hk using hb
        have hhalf : ∀ z : ℤ, (1 / 4 : ℝ) ≤ ((z : ℝ) + 1 / 2) ^ 2 := fun z => by
          have hz : (1 : ℤ) ≤ (2 * z + 1) ^ 2 := by
            rcases le_or_gt 0 z with hzz | hzz <;> nlinarith
          have hzr : (1 : ℝ) ≤ (2 * (z : ℝ) + 1) ^ 2 := by exact_mod_cast hz
          linarith
        have h0' : (1 / 4 : ℝ) ≤ ((k 0 : ℝ) + 1 / 2 - 1) ^ 2 := by
          convert hhalf (k 0 - 1) using 2
          push_cast; ring
        simp only [hk]
        linarith [h0', hhalf (k 1), hhalf (k 2), hhalf (k 3), hhalf (k 4),
          hhalf (k 5), hhalf (k 6), hhalf (k 7)]
    · rw [← sq_eq_sq₀ (norm_nonneg x0) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
      norm_num [x0]
  · intro x hx
    let n : Fin 8 → ℤ := fun i => round (x.ofLp i)
    let r : Fin 8 → ℝ := fun i => x.ofLp i - (n i : ℝ)
    let a : Fin 8 → ℝ := fun i => |r i|
    have hr : ∀ i, a i ≤ 1 / 2 := fun i => abs_sub_round (x.ofLp i)
    obtain ⟨jmax, _, hjmax⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
    obtain ⟨kmin, _, hkmin⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
    set b1 : ℝ := a kmin
    set b8 : ℝ := a jmax
    have hI1 : ‖x‖ ^ 2 ≤ (∑ i : Fin 8, a i ^ 2) + (1 - 2 * b8) := by
      by_cases heven : Even (∑ i : Fin 8, n i)
      · rcases heven with ⟨m, hm⟩
        let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun i => (n i : ℝ))
        have hv : v ∈ E8Lattice := by
          refine ⟨Or.inl (fun i => ⟨n i, rfl⟩), ⟨m, ?_⟩⟩
          simp only [v]
          exact_mod_cast (show ∑ i : Fin 8, n i = 2 * m by omega)
        have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx v hv) 2
        have hsub : ‖x - v‖ ^ 2 = ∑ i : Fin 8, a i ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [v, a, r, Real.norm_eq_abs, sq_abs]
        have hb8_le : 0 ≤ 1 - 2 * b8 := by linarith [hr jmax]
        linarith
      · rw [Int.not_even_iff_odd] at heven
        rcases heven with ⟨m, hm⟩
        let step : ℤ := if 0 ≤ r jmax then 1 else -1
        let n' : Fin 8 → ℤ := fun i => if i = jmax then n jmax + step else n i
        have hsum_n' : ∑ i : Fin 8, n' i = 2 * (m + (if 0 ≤ r jmax then 1 else 0)) := by
          have hdiff : ∑ i : Fin 8, n' i = (∑ i : Fin 8, n i) + step := by
            have : ∑ i : Fin 8, (n' i - n i) = step := by
              rw [Finset.sum_eq_single jmax]
              · simp [n']
              · intro i _ hij; simp [n', hij]
              · intro h; exact absurd (Finset.mem_univ jmax) h
            linarith [Finset.sum_sub_distrib (f := n') (g := n) (s := Finset.univ)]
          rw [hdiff, hm]
          dsimp [step]
          split_ifs <;> ring
        let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun i => (n' i : ℝ))
        have hv : v ∈ E8Lattice := by
          refine ⟨Or.inl (fun i => ⟨n' i, rfl⟩), ⟨m + (if 0 ≤ r jmax then 1 else 0), ?_⟩⟩
          simp only [v]
          exact_mod_cast hsum_n'
        have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx v hv) 2
        have hsub : ‖x - v‖ ^ 2 = (∑ i : Fin 8, a i ^ 2) + (1 - 2 * b8) := by
          rw [EuclideanSpace.norm_sq_eq,
            ← Finset.add_sum_erase Finset.univ (fun i => ‖(x - v).ofLp i‖ ^ 2) (Finset.mem_univ jmax),
            ← Finset.add_sum_erase Finset.univ (fun i => a i ^ 2) (Finset.mem_univ jmax)]
          have hj : ‖(x - v).ofLp jmax‖ ^ 2 = (1 - b8) ^ 2 := by
            simp only [PiLp.sub_apply, v, n', ite_true, Real.norm_eq_abs, sq_abs]
            have hxj : x.ofLp jmax - ((n jmax + step : ℤ) : ℝ) = r jmax - (step : ℝ) := by
              dsimp [r]; push_cast; ring
            rw [hxj]
            by_cases h0 : 0 ≤ r jmax
            · simp only [step, h0, ite_true, Int.cast_one, b8, a, abs_of_nonneg h0]; ring
            · have hlt : r jmax < 0 := lt_of_not_ge h0
              simp only [step, h0, ite_false, Int.cast_neg, Int.cast_one, b8, a, abs_of_neg hlt]; ring
          have hrest : ∑ i ∈ Finset.univ.erase jmax, ‖(x - v).ofLp i‖ ^ 2 =
              ∑ i ∈ Finset.univ.erase jmax, a i ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ jmax := (Finset.mem_erase.mp hi).1
            simp [v, n', hij, a, r, Real.norm_eq_abs, sq_abs]
          rw [hj, hrest]
          ring
        linarith
    have hH1 : ‖x‖ ^ 2 ≤ 2 + 2 * b1 - (∑ i : Fin 8, a i) + (∑ i : Fin 8, a i ^ 2) := by
      let h : Fin 8 → ℤ := fun i => if 0 ≤ r i then n i else n i - 1
      have hterm : ∀ i, (x.ofLp i - ((h i : ℝ) + 1 / 2)) ^ 2 = (1 / 2 - a i) ^ 2 := fun i => by
        by_cases h0 : 0 ≤ r i
        · simp only [h, h0, ite_true, a, abs_of_nonneg h0]
          have : x.ofLp i - ((n i : ℝ) + 1 / 2) = r i - 1 / 2 := by dsimp [r]; ring
          rw [this]; ring
        · have hlt : r i < 0 := lt_of_not_ge h0
          simp only [h, h0, ite_false, a, abs_of_neg hlt]
          have : x.ofLp i - (((n i - 1 : ℤ) : ℝ) + 1 / 2) = r i + 1 / 2 := by
            dsimp [r]; push_cast; ring
          rw [this]; ring
      have hsum_id : ∑ i : Fin 8, (1 / 2 - a i) ^ 2 = 2 - (∑ i : Fin 8, a i) + (∑ i : Fin 8, a i ^ 2) := by
        have hcongr : ∑ i : Fin 8, (1 / 2 - a i) ^ 2 =
            ∑ i : Fin 8, (1 / 4 - a i + a i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        norm_num
      by_cases heven : Even (∑ i : Fin 8, h i)
      · rcases heven with ⟨m, hm⟩
        let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun i => (h i : ℝ) + 1 / 2)
        have hv : v ∈ E8Lattice := by
          refine ⟨Or.inr (fun i => ⟨h i, rfl⟩), ⟨m + 2, ?_⟩⟩
          simp only [v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hsumh : (∑ i : Fin 8, (h i : ℝ)) = 2 * (m : ℝ) := by
            exact_mod_cast (show ∑ i : Fin 8, h i = 2 * m by omega)
          rw [hsumh]; push_cast; ring
        have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx v hv) 2
        have hsub : ‖x - v‖ ^ 2 = 2 - (∑ i : Fin 8, a i) + (∑ i : Fin 8, a i ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq]
          have hcongr : ∑ i : Fin 8, ‖(x - v).ofLp i‖ ^ 2 = ∑ i : Fin 8, (1 / 2 - a i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [PiLp.sub_apply, v, Real.norm_eq_abs, sq_abs]
            exact hterm i
          rw [hcongr, hsum_id]
        have hb1_nn : 0 ≤ b1 := abs_nonneg _
        linarith
      · rw [Int.not_even_iff_odd] at heven
        rcases heven with ⟨m, hm⟩
        let step : ℤ := if 0 ≤ r kmin then -1 else 1
        let h' : Fin 8 → ℤ := fun i => if i = kmin then h kmin + step else h i
        have hsum_h' : ∑ i : Fin 8, h' i = 2 * (m + (if 0 ≤ r kmin then 0 else 1)) := by
          have hdiff : ∑ i : Fin 8, h' i = (∑ i : Fin 8, h i) + step := by
            have : ∑ i : Fin 8, (h' i - h i) = step := by
              rw [Finset.sum_eq_single kmin]
              · simp [h']
              · intro i _ hij; simp [h', hij]
              · intro h0; exact absurd (Finset.mem_univ kmin) h0
            linarith [Finset.sum_sub_distrib (f := h') (g := h) (s := Finset.univ)]
          rw [hdiff, hm]
          dsimp [step]
          split_ifs <;> ring
        let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun i => (h' i : ℝ) + 1 / 2)
        have hv : v ∈ E8Lattice := by
          refine ⟨Or.inr (fun i => ⟨h' i, rfl⟩), ⟨m + (if 0 ≤ r kmin then 0 else 1) + 2, ?_⟩⟩
          simp only [v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hsumh : (∑ i : Fin 8, (h' i : ℝ)) =
              2 * ((m + (if 0 ≤ r kmin then 0 else 1) : ℤ) : ℝ) := by
            exact_mod_cast hsum_h'
          rw [hsumh]; push_cast; ring
        have hxv := pow_le_pow_left₀ (norm_nonneg x) (hx v hv) 2
        have hsub : ‖x - v‖ ^ 2 = 2 + 2 * b1 - (∑ i : Fin 8, a i) + (∑ i : Fin 8, a i ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq,
            ← Finset.add_sum_erase Finset.univ (fun i => ‖(x - v).ofLp i‖ ^ 2) (Finset.mem_univ kmin)]
          have hk_term : ‖(x - v).ofLp kmin‖ ^ 2 = (1 / 2 + b1) ^ 2 := by
            simp only [PiLp.sub_apply, v, h', ite_true, Real.norm_eq_abs, sq_abs]
            by_cases h0 : 0 ≤ r kmin
            · simp only [h, step, h0, ite_true, b1, a, abs_of_nonneg h0]
              have : x.ofLp kmin - (((n kmin + -1 : ℤ) : ℝ) + 1 / 2) = r kmin + 1 / 2 := by
                dsimp [r]; push_cast; ring
              rw [this]; ring
            · have hlt : r kmin < 0 := lt_of_not_ge h0
              simp only [h, step, h0, ite_false, b1, a, abs_of_neg hlt]
              have : x.ofLp kmin - (((n kmin - 1 + 1 : ℤ) : ℝ) + 1 / 2) = r kmin - 1 / 2 := by
                dsimp [r]; push_cast; ring
              rw [this]; ring
          have hrest : ∑ i ∈ Finset.univ.erase kmin, ‖(x - v).ofLp i‖ ^ 2 =
              ∑ i ∈ Finset.univ.erase kmin, (1 / 2 - a i) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ kmin := (Finset.mem_erase.mp hi).1
            simp only [PiLp.sub_apply, v, h', hij, ite_false, Real.norm_eq_abs, sq_abs]
            exact hterm i
          have hsum_id' := hsum_id
          rw [← Finset.add_sum_erase Finset.univ (fun i => (1 / 2 - a i) ^ 2)
            (Finset.mem_univ kmin)] at hsum_id'
          rw [hk_term, hrest]
          have : (1 / 2 + b1) ^ 2 - (1 / 2 - b1) ^ 2 = 2 * b1 := by ring
          have hb1_def : b1 = a kmin := rfl
          linarith [hsum_id']
        linarith
    have hcore := e8_covering_core a b1 b8 (abs_nonneg _) (hr jmax)
      (fun i => ⟨hkmin i (Finset.mem_univ i), hjmax i (Finset.mem_univ i)⟩)
    rcases hcore with h1 | h2 <;> linarith

private lemma e8_inner_int :
    ∀ x ∈ E8Lattice, ∀ y ∈ E8Lattice, ∃ k : ℤ, inner ℝ x y = (k : ℝ) / (1 : ℕ) := by
  rintro x ⟨hx, mx, hmx⟩ y ⟨hy, my, hmy⟩
  rw [PiLp.inner_apply, Fin.sum_univ_eight]
  simp only [RCLike.inner_apply, conj_trivial, Nat.cast_one, div_one]
  rw [Fin.sum_univ_eight] at hmx hmy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · choose a ha using hx; choose b hb using hy
    refine ⟨a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 +
      a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7, ?_⟩
    simp [ha, hb]; ring
  · choose a ha using hx; choose b hb using hy
    have hsum_a : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 = 2 * mx := by
      have : ((a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 : ℤ) : ℝ) = ((2 * mx : ℤ) : ℝ) := by
        push_cast; rw [← ha 0, ← ha 1, ← ha 2, ← ha 3, ← ha 4, ← ha 5, ← ha 6, ← ha 7]; exact hmx
      exact Int.cast_injective this
    refine ⟨a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 +
      a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7 + mx, ?_⟩
    simp only [ha, hb]
    have ha0 : (a 0 : ℝ) = 2 * (mx : ℝ) - a 1 - a 2 - a 3 - a 4 - a 5 - a 6 - a 7 := by
      exact_mod_cast (by omega : a 0 = 2 * mx - a 1 - a 2 - a 3 - a 4 - a 5 - a 6 - a 7)
    push_cast; rw [ha0]; ring
  · choose a ha using hx; choose b hb using hy
    have hsum_b : b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 = 2 * my := by
      have : ((b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 : ℤ) : ℝ) = ((2 * my : ℤ) : ℝ) := by
        push_cast; rw [← hb 0, ← hb 1, ← hb 2, ← hb 3, ← hb 4, ← hb 5, ← hb 6, ← hb 7]; exact hmy
      exact Int.cast_injective this
    refine ⟨a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 +
      a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7 + my, ?_⟩
    simp only [ha, hb]
    have hb0 : (b 0 : ℝ) = 2 * (my : ℝ) - b 1 - b 2 - b 3 - b 4 - b 5 - b 6 - b 7 := by
      exact_mod_cast (by omega : b 0 = 2 * my - b 1 - b 2 - b 3 - b 4 - b 5 - b 6 - b 7)
    push_cast; rw [hb0]; ring
  · choose a ha using hx; choose b hb using hy
    have hsum_a : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 = 2 * (mx - 2) := by
      have : ((a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 : ℤ) : ℝ) = ((2 * (mx - 2) : ℤ) : ℝ) := by
        push_cast; rw [ha 0, ha 1, ha 2, ha 3, ha 4, ha 5, ha 6, ha 7] at hmx; linarith
      exact Int.cast_injective this
    have hsum_b : b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 = 2 * (my - 2) := by
      have : ((b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 : ℤ) : ℝ) = ((2 * (my - 2) : ℤ) : ℝ) := by
        push_cast; rw [hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7] at hmy; linarith
      exact Int.cast_injective this
    refine ⟨a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 +
      a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7 + (mx - 2) + (my - 2) + 2, ?_⟩
    simp only [ha, hb]
    have ha0 : (a 0 : ℝ) = 2 * (mx : ℝ) - 4 - a 1 - a 2 - a 3 - a 4 - a 5 - a 6 - a 7 := by
      exact_mod_cast (by omega : a 0 = 2 * mx - 4 - a 1 - a 2 - a 3 - a 4 - a 5 - a 6 - a 7)
    have hb0 : (b 0 : ℝ) = 2 * (my : ℝ) - 4 - b 1 - b 2 - b 3 - b 4 - b 5 - b 6 - b 7 := by
      exact_mod_cast (by omega : b 0 = 2 * my - 4 - b 1 - b 2 - b 3 - b 4 - b 5 - b 6 - b 7)
    push_cast; rw [ha0, hb0]; ring

private lemma e8_shell_12_u_bound :
    ∀ u ∈ E8Lattice, u ≠ 0 → ‖u‖ ^ 2 < 4 * (1 / 4 : ℝ) ^ 2 * 12 →
      (1 / 4 : ℝ) * ((⌊((1 : ℕ) : ℝ) * Real.sqrt (12 * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) / (1 : ℕ) ≤ ‖u‖ ^ 2 / 2 := by
  intro u hu hu0 hlt
  obtain ⟨K, hK, husq⟩ := e8_norm_sq_even_int hu hu0
  have hK1 : K = 1 := by
    have hr : ((2 * K : ℤ) : ℝ) < 3 := by linarith
    have : 2 * K < 3 := by exact_mod_cast hr
    omega
  have hu2 : ‖u‖ ^ 2 = 2 := by rw [husq, hK1]; norm_num
  rw [hu2]
  have hsqrt : Real.sqrt 24 < (5 : ℤ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hfl : ⌊Real.sqrt 24⌋ ≤ 4 := by
    have := Int.floor_lt.mpr hsqrt
    omega
  have hflr : ((⌊Real.sqrt 24⌋ : ℤ) : ℝ) ≤ 4 := by exact_mod_cast hfl
  norm_num
  linarith

private lemma e8_shell_exclusion :
    ∀ v ∈ E8Lattice, v ≠ 0 → ‖v‖ ^ 2 < 14 →
      cellDist E8Lattice v < Metric.diam (voronoiCell E8Lattice) := by
  intro v hv hv0 hv14
  have hdiam : Metric.diam (voronoiCell E8Lattice) = 2 := by
    rw [diam_voronoiCell_eq_two_mul_coveringRadius e8_isFullLattice, e8_coveringRadius]
    norm_num
  rw [hdiam]
  obtain ⟨M, hM, hvsq⟩ := e8_norm_sq_even_int hv hv0
  have hMle : M ≤ 6 := by
    have : ((2 * M : ℤ) : ℝ) < 14 := by linarith
    have : 2 * M < 14 := by exact_mod_cast this
    omega
  by_cases hM6 : M = 6
  · have hN : ‖v‖ ^ 2 = 12 := by rw [hvsq, hM6]; norm_num
    have hrad := (lem_radial_witness_proof (by norm_num) E8Lattice e8_isFullLattice 1 one_pos
      e8_inner_int v hv 12 hN (1 / 4) (by norm_num) (by norm_num) e8_shell_12_u_bound).2
    have hsqrt12 : (1 - 2 * (1 / 4 : ℝ)) * Real.sqrt 12 < 2 := by
      have hs : Real.sqrt 12 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    linarith
  · have hM5 : M ≤ 5 := by omega
    have hv10 : ‖v‖ ^ 2 ≤ 10 := by
      rw [hvsq]
      exact_mod_cast (show 2 * M ≤ 10 by omega)
    have hmin_le : minNorm E8Lattice ≤ ‖v‖ := minNorm_le_norm e8_isFullLattice hv hv0
    have hinr := lem_inradius_proof (by norm_num) E8Lattice e8_isFullLattice v hmin_le
    rw [e8_minNorm] at hinr
    have hv_le_sq10 : ‖v‖ ≤ Real.sqrt 10 := by
      rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt hv10
    have hlt_gap : Real.sqrt 10 - Real.sqrt 2 < 2 := by
      have h1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsq : Real.sqrt 10 < 2 + Real.sqrt 2 := by
        rw [Real.sqrt_lt' (by positivity)]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      linarith
    linarith

private lemma e8_sublattice_minNorm :
    minNorm (eisensteinSublattice omega8 3 1 E8Lattice) = Real.sqrt 14 := by
  let Γ := eisensteinSublattice omega8 3 1 E8Lattice
  have hΓ_full : IsFullLattice 8 Γ := eisensteinSublattice_isFullLattice e8_isEisenstein 3 1 (by decide)
  have h7 : ∀ x : EuclideanSpace ℝ (Fin 8), ‖eisensteinMul omega8 3 1 x‖ ^ 2 = 7 * ‖x‖ ^ 2 := by
    intro x
    rw [eisensteinMul_norm_sq_local omega8 (fun y => omega8Fun_quad y)]
    norm_num
  let w0 : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![1, 1, 0, 0, 0, 0, 0, 0]
  have hw0Λ : w0 ∈ E8Lattice :=
    ⟨Or.inl (fun i => ⟨![1, 1, 0, 0, 0, 0, 0, 0] i, by fin_cases i <;> simp [w0]⟩),
      ⟨1, by rw [Fin.sum_univ_eight]; norm_num [w0]⟩⟩
  have hw0_sq : ‖w0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]; norm_num [w0]
  let v0 : EuclideanSpace ℝ (Fin 8) := eisensteinMul omega8 3 1 w0
  have hv0Γ : v0 ∈ Γ := ⟨w0, hw0Λ, rfl⟩
  have hv0_sq : ‖v0‖ ^ 2 = 14 := by dsimp [v0]; rw [h7, hw0_sq]; norm_num
  have hv0_norm : ‖v0‖ = Real.sqrt 14 := by rw [← hv0_sq, Real.sqrt_sq (norm_nonneg v0)]
  have hv0_ne : v0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hv0_norm]; positivity)
  refine le_antisymm ?_ ?_
  · exact (minNorm_le_norm hΓ_full hv0Γ hv0_ne).trans_eq hv0_norm
  · refine le_csInf ⟨‖v0‖, v0, hv0Γ, hv0_ne, rfl⟩ ?_
    rintro _ ⟨v, ⟨x, hxΛ, rfl⟩, hv_ne, rfl⟩
    have hx_ne : x ≠ 0 := by
      rintro rfl
      simp [eisensteinMul] at hv_ne
    have hmin_x : Real.sqrt 2 ≤ ‖x‖ := by
      rw [← e8_minNorm]
      exact minNorm_le_norm e8_isFullLattice hxΛ hx_ne
    have hsq_x : 2 ≤ ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hmin_x 2
      rwa [Real.sq_sqrt (by norm_num)] at this
    have hsq_v : 14 ≤ ‖eisensteinMul omega8 3 1 x‖ ^ 2 := by rw [h7]; linarith
    exact (Real.sqrt_le_left (norm_nonneg _)).mpr hsq_v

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
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe 8 2401 ℓ) := by
  refine ⟨⟨omega4, ?_⟩, ⟨omega6, ?_⟩, ⟨omega8, ?_⟩⟩
  · simpa using eisenstein_sqrt2_cor (by norm_num) D4Lattice omega4 d4_isEisenstein
      d4_coveringRadius d4_minNorm
  · simpa using eisenstein_sqrt2_cor (by norm_num) E6DualLattice omega6 e6_isEisenstein
      e6_coveringRadius e6_minNorm
  · simpa using eisenstein_sqrt2_cor (by norm_num) E8Lattice omega8 e8_isEisenstein
      e8_coveringRadius e8_minNorm

theorem thm_e8_floor_proof
    (hBlichfeldt : ∀ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 8)),
      IsFullLattice 8 Γ → minNorm Γ ^ 8 ≤ (2 : ℝ) ^ 4 * ZLattice.covolume Γ.toIntSubmodule) :
    (∀ Γ ≤ E8Lattice, IsFullLattice 8 Γ → 1 ≤ coloringWidth E8Lattice Γ →
      2401 ≤ Γ.relIndex E8Lattice) ∧
    (∃ Γ ≤ E8Lattice, IsFullLattice 8 Γ ∧ 1 < coloringWidth E8Lattice Γ ∧
      Γ.relIndex E8Lattice = 2401) := by
  refine ⟨?_, ?_⟩
  · intro Γ hle hΓ hwidth
    have hHermite : minNorm Γ ^ 8 ≤ Real.sqrt ((2 : ℝ) ^ 8) * ZLattice.covolume Γ.toIntSubmodule := by
      have hsq : Real.sqrt ((2 : ℝ) ^ 8) = (2 : ℝ) ^ 4 := by
        rw [show (2 : ℝ) ^ 8 = ((2 : ℝ) ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      exact hBlichfeldt Γ hΓ
    have hfloor := prop_shell_floor_proof (by norm_num) E8Lattice Γ e8_isFullLattice hΓ hle
      2 14 (by norm_num) (by norm_num) hHermite e8_shell_exclusion hwidth
    rw [e8_covolume, mul_one, show (14 : ℝ) ^ 8 = (14 ^ 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (2 : ℝ) ^ 8 = (2 ^ 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hfloor
    norm_num at hfloor
    exact_mod_cast hfloor
  · obtain ⟨hE, _, hwidth, hidx, _⟩ :=
      eisenstein_sqrt2_cor (by norm_num) E8Lattice omega8 e8_isEisenstein
        e8_coveringRadius e8_minNorm
    refine ⟨eisensteinSublattice omega8 3 1 E8Lattice,
      eisensteinSublattice_le hE 3 1,
      eisensteinSublattice_isFullLattice hE 3 1 (by decide), ?_, by simpa using hidx⟩
    rw [hwidth, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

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
  let Γ := eisensteinSublattice omega8 3 1 E8Lattice
  have hΓ_full : IsFullLattice 8 Γ := eisensteinSublattice_isFullLattice e8_isEisenstein 3 1 (by decide)
  have hΓ_le : Γ ≤ E8Lattice := eisensteinSublattice_le e8_isEisenstein 3 1
  obtain ⟨_, _, hwidth, hidx, _⟩ :=
    eisenstein_sqrt2_cor (by norm_num) E8Lattice omega8 e8_isEisenstein
      e8_coveringRadius e8_minNorm
  have hgt1 : 1 < coloringWidth E8Lattice Γ := by
    rw [hwidth, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcovΓ : ZLattice.covolume Γ.toIntSubmodule = 2401 := by
    rw [isFullLattice_covolume_sublattice e8_isFullLattice hΓ_full hΓ_le, e8_covolume, mul_one]
    have hidx' : Γ.relIndex E8Lattice = 2401 := by simpa using hidx
    rw [hidx']
    norm_num
  have hminΓ_pow : minNorm Γ ^ 8 ≤ Real.sqrt ((2 : ℝ) ^ 8) * ZLattice.covolume Γ.toIntSubmodule := by
    rw [e8_sublattice_minNorm, hcovΓ]
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by norm_num),
      show (2 : ℝ) ^ (2 * 4) = ((2 : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    norm_num
  have hminE8_pow : minNorm E8Lattice ^ 8 ≤ (2 : ℝ) ^ 4 * ZLattice.covolume E8Lattice.toIntSubmodule := by
    rw [e8_minNorm, e8_covolume]
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  let v12 : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![2, 2, 2, 0, 0, 0, 0, 0]
  have hv12 : v12 ∈ E8Lattice :=
    ⟨Or.inl (fun i => ⟨![2, 2, 2, 0, 0, 0, 0, 0] i, by fin_cases i <;> simp [v12]⟩),
      ⟨3, by rw [Fin.sum_univ_eight]; norm_num [v12]⟩⟩
  have hv12_sq : ‖v12‖ ^ 2 = 12 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]; norm_num [v12]
  obtain ⟨w, hwΛ, _, hwmin⟩ := exists_minNorm (by norm_num) e8_isFullLattice
  exact ⟨omega8, e8_isEisenstein, hΓ_full, hΓ_le, hgt1, ⟨w, hwΛ, hwmin⟩,
    e8_inner_int, e8_shell_exclusion, hminΓ_pow, hminE8_pow,
    ⟨v12, hv12, hv12_sq, e8_shell_12_u_bound⟩⟩

end UpperBoundsChromaticNumbers
