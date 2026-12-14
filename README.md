# New Upper Bounds for the Chromatic Numbers of Euclidean Spaces (Lean 4)

A Lean 4 / Mathlib formalization of **Leonid L. Ivanov** and **Nadezhda V. Glushkova**,
*New upper bounds for the chromatic numbers of Euclidean spaces*,
[arXiv:2609.20436v1](https://arxiv.org/abs/2609.20436v1) (`math.CO`).

- Palomar Registry: [PALOMAR-2026-12-14-000075](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000075)
- Zenodo archive: [10.5281/zenodo.25215749](https://doi.org/10.5281/zenodo.25215749) (all versions)

The entry names the commit that was registered. Descriptions and doc comments were corrected here
after it, with no change to a statement or a proof.

## What the Paper Proves

Ivanov and Glushkova establish new upper bounds on the chromatic numbers $\chi(\mathbb{R}^n)$ and
forbidden-interval chromatic numbers $\chi(\mathbb{R}^n, [1, \ell])$ of Euclidean spaces via
periodic Voronoi-cell lattice colorings $(\Lambda, \Gamma)$:

1. **Lattice-coloring width framework (Section 2):** A lattice pair $\Gamma \le \Lambda \subset \mathbb{R}^n$
   with width $d(\Lambda, \Gamma) = D(\Gamma) / \operatorname{diam}(V_0(\Lambda)) > 1$ yields
   $\chi(\mathbb{R}^n, [1, \ell]) \le [\Lambda : \Gamma]$ for every $1 \le \ell < d(\Lambda, \Gamma)$,
   and the cell-separation distance satisfies $D(v) = 2\operatorname{dist}(v/2, V_0)$.
2. **Explicit rational-certificate bounds in $\mathbb{R}^4$ and $\mathbb{R}^5$ (Sections 3.1–3.2):**
   Full-rank lattice pairs $(\Lambda, \Gamma)$ of index $43$ (width $> 1.00411$) in $\mathbb{R}^4$ and
   index $132$ (width $> 101/100$) in $\mathbb{R}^5$, proving $\chi(\mathbb{R}^4, [1, \ell]) \le 43$
   for $1 \le \ell \le 1.00411$ and $\chi(\mathbb{R}^5, [1, \ell]) \le 132$ for $1 \le \ell \le 101/100$,
   and exhibiting counterexamples to the lattice-coloring optimality conjectures of Arman, Bondarenko,
   Prymak, and Radchenko (`arXiv:2112.13438`) in dimensions $4$ and $5$.
3. **Eisenstein lattices and the orthogonal product rule (Section 4):** For any full-rank lattice
   $\Lambda$ equipped with an orthogonal order-$3$ isometry $\omega$ ($\omega^2 + \omega + I = 0$)
   preserving $\Lambda$, the exact Eisenstein identity $D(\alpha\Lambda) = 2\lambda_1(\Lambda)\operatorname{dist}(\alpha/2, H_1)$
   and index formula $[\Lambda : \alpha\Lambda] = |\alpha|^n$ hold for every $\alpha \in \mathbb{Z}[\omega] \setminus \{0\}$. Combining this with $\rho = \sqrt{2}$
   for $D_4$, $E_6^*$, and $E_8$ yields exact widths $\sqrt{7/6}$ and colorings of indices $49$, $343$,
   and $2401$. An orthogonal direct-sum product rule then gives
   $\chi(\mathbb{R}^{10}, [1, \ell]) \le 45619$ for $1 \le \ell < \sqrt{217/214}$ (via $E_8 \oplus A_2$,
   breaking $3^{10}$ in $\mathbb{R}^{10}$) and $\chi(\mathbb{R}^9, [1, \ell]) \le 9604$ for
   $1 \le \ell < \sqrt{63/61}$ (via $E_8 \oplus \mathbb{Z}$).
4. **Shell-exclusion index floors and optimality on $E_8$ (Section 5):** An inradius upper bound
   $D(v) \le \|v\| - \lambda_1(\Lambda)$ whenever $\|v\| \ge \lambda_1(\Lambda)$, a Hermite-constant shell floor for $[\Lambda : \Gamma]$,
   a radial Voronoi witness lemma, and Theorem 5.4: if $\Gamma \subset E_8$ defines a proper coloring,
   then $[\,E_8 : \Gamma\,] \ge 2401$, with equality for $(3+\omega)E_8$. The paper's proof cites
   Blichfeldt's value $\gamma_8 = 2$ of the Hermite constant and uses properness only through
   $D(\Gamma) \ge \operatorname{diam} V_0$, that is, width at least $1$. The Lean statement
   `thm_e8_floor` takes $\gamma_8 \le 2$ as an explicit hypothesis and proves the floor for every
   full-rank sublattice $\Gamma \le E_8$ of width $d(E_8, \Gamma) \ge 1$; it does not derive that
   width condition from a separate definition of a proper coloring.

## Formalized Statements

The formal specification lives in [`Challenge.lean`](Challenge.lean) (15 compared theorems, listed
in [`comparator.json`](comparator.json)), built over the shared definitions in
[`UpperBoundsChromaticNumbers/Defs.lean`](UpperBoundsChromaticNumbers/Defs.lean):

| Paper result | Lean declaration (`UpperBoundsChromaticNumbers.*`) | Status |
|---|---|---|
| Proposition 2.1 | `prop_width_criterion` | Proved |
| Lemma 2.2 | `lem_midpoint` | Proved |
| Theorem 3.1 ($\mathbb{R}^4$, index 43) | `thm_dim4_43` | Proved; the lattice pair is stated to exist and is not named as the paper's |
| Theorem 3.2 ($\mathbb{R}^5$, index 132) | `thm_dim5_132` | Proved; the lattice pair is stated to exist and is not named as the paper's |
| Proposition 4.1 | `prop_planar_lower` | Proved |
| Proposition 4.3 | `prop_eisenstein_upper` | Proved (directly; the general Lemma 4.2 is not formalized) |
| Theorem 4.4 & index formula, for $\alpha \ne 0$ | `thm_eisenstein_identity` | Proved; the index formula is adapted where the sentence that opens Section 4 prints it without $\alpha \ne 0$ |
| Corollary 4.5 ($D_4, E_6^*, E_8$) | `cor_exact_widths_D4_E6Dual_E8` | Proved |
| Proposition 4.6 | `prop_product_rule` | Proved |
| Theorem 4.7 ($\mathbb{R}^{10}$, 45619) | `thm_dim10_45619` | Proved |
| Corollary 4.8 ($\mathbb{R}^9$, 9604) | `cor_dim9_9604` | Proved |
| Lemma 5.1 | `lem_inradius` | Proved |
| Proposition 5.2 | `prop_shell_floor` | Conditional (explicit `hHermite`); floor stated for width $\ge 1$ |
| Lemma 5.3 | `lem_radial_witness` | Adapted (states $v \in \Lambda$, which the printed lemma omits and its proof uses) |
| Theorem 5.4 ($E_8$ floor $\ge 2401$) | `thm_e8_floor` | Conditional (explicit Blichfeldt `hBlichfeldt`: $\gamma_8 \le 2$); floor stated for width $\ge 1$ |

A non-vacuity check is proved in
[`UpperBoundsChromaticNumbers/Basic.lean`](UpperBoundsChromaticNumbers/Basic.lean)
(`main_result_hypotheses_satisfiable`): the hypotheses of the parameterized theorems and of the
conditional `prop_shell_floor` (at $\gamma = 2$, $s^* = 14$) hold together on $E_8$ and
$(3+\omega)E_8$. For `thm_e8_floor` it checks the Blichfeldt inequality at these two lattices only.
The universal hypothesis `hBlichfeldt` (the inequality for every full-rank lattice in
$\mathbb{R}^8$) is Blichfeldt's theorem; it is not proved here and remains an explicit hypothesis.

## Proof Architecture

- [`UpperBoundsChromaticNumbers/Defs.lean`](UpperBoundsChromaticNumbers/Defs.lean) — All 22 custom definitions matching `Challenge.lean` in identical declaration order.
- [`UpperBoundsChromaticNumbers/Lemmas/LatticeBasic.lean`](UpperBoundsChromaticNumbers/Lemmas/LatticeBasic.lean) — Full-rank lattice properties, Voronoi cell compactness and nearest-point existence, sublattice covolume/index identity, Proposition 2.1, Lemma 2.2, Lemma 5.1, Proposition 5.2 (conditionally on `hHermite`, for width $\ge 1$), and Lemma 5.3 (adapted: it assumes $v \in \Lambda$). Also supporting theorems outside the comparison: central symmetry and convexity of $V_0$, $\operatorname{diam} V_0 = 2R$, $V_0$ inside the ball of radius $R$, and $D(v) \ge \|v\| - \operatorname{diam} V_0$.
- [`UpperBoundsChromaticNumbers/Lemmas/Eisenstein.lean`](UpperBoundsChromaticNumbers/Lemmas/Eisenstein.lean) — Hexagonal Voronoi cell geometry (`hexCell`, `hexDist`; private lemmas give $H_1$ by its inequalities and bound $|z|^2 \le 1/3$ on it), Proposition 4.1, Proposition 4.3 (proved directly, without the general Lemma 4.2), the index formula $[\Lambda : \alpha\Lambda] = |\alpha|^n$ for $\alpha \ne 0$, and Theorem 4.4.
- [`UpperBoundsChromaticNumbers/Lemmas/ConcreteLattices.lean`](UpperBoundsChromaticNumbers/Lemmas/ConcreteLattices.lean) — Explicit Eisenstein isometries and direct Lean proofs of $\rho = \sqrt{2}$ for $D_4$, $E_6^*$, and $E_8$, proving Corollary 4.5 for these three lattices, Theorem 5.4 for sublattices of width $\ge 1$ (conditionally on `hBlichfeldt`), and `main_result_hypotheses_satisfiable`.
- [`UpperBoundsChromaticNumbers/Lemmas/ProductRule.lean`](UpperBoundsChromaticNumbers/Lemmas/ProductRule.lean) — Orthogonal block direct-sum Voronoi geometry and Proposition 4.6, plus $A_2$ and $\mathbb{Z}$ factor proofs for Theorem 4.7 ($\mathbb{R}^{10}$) and Corollary 4.8 ($\mathbb{R}^9$). A private lemma there proves that the planar block $(5+2\omega)\mathbb{Z}[\omega]$ has index $19$ and width $\sqrt{31}/2$.
- [`UpperBoundsChromaticNumbers/Lemmas/PolytopeClosure.lean`](UpperBoundsChromaticNumbers/Lemmas/PolytopeClosure.lean) — General soundness proofs for the computational certificates: explicit integer Cholesky Gram embedding, Hahn–Banach 1-skeleton normal-cone closure for covering radii, Fincke–Pohst integer-Cholesky window completeness, supporting-vector Cauchy–Schwarz lower bounds on `cellDist`, and balanced-tree kernel checkers (`CertTree`, `FPTree`).
- [`UpperBoundsChromaticNumbers/Lemmas/Cert/Dim4Cert.lean`](UpperBoundsChromaticNumbers/Lemmas/Cert/Dim4Cert.lean) and [`UpperBoundsChromaticNumbers/Lemmas/Cert/Dim5Cert.lean`](UpperBoundsChromaticNumbers/Lemmas/Cert/Dim5Cert.lean) — Generated kernel-checked certificates (`decide +kernel`, with tamper-test theorems for the three certificate entry points `checkFacets`, `checkVerts` and `checkFPTree`) proving Theorems 3.1 and 3.2. The dimension 4 module also proves $\det T = 43$ for the paper's matrix $T$, as a private theorem.
- [`tools/gen_certificates.py`](tools/gen_certificates.py) — Standalone standard-library Python generator (floating point only proposes search bounds; every certificate value is computed and asserted in exact fractions) deriving all Voronoi facets, antipodal 1-skeleton trees, LLL-reduced sublattice bases, Fincke–Pohst trees, and supporting-vector certificates directly from the paper's rational Gram matrices and sublattices.
- [`Solution.lean`](Solution.lean) — Wires all 15 `Challenge` theorems to their proofs.

## What Is Not Formalized

The complete result-by-result inventory is recorded in `alignment.statements` in
[`formalization.yaml`](formalization.yaml). The omitted items are:

- **Theorems 3.3 and 3.4** ($\chi(\mathbb{R}^7, [1, 103/100]) \le 1029$ and $\chi(\mathbb{R}^9) \le 7203$),
  the Section 3.3 general lamination prose bounds and the data of its 7-dimensional construction
  ($\lambda_1^2 = 3$ for $\tfrac34 M$, $\det C = 1029$), the 64-piece 6D refinement bound, the
  Section 3.4 data (Smith form of $C$, the a priori diameter bound), and the remark that $7203$
  supersedes $9604$
  (omitted for size: the 7D and 9D Voronoi cells have $30{,}368$ and $1{,}654{,}230$ vertices).
- **Proposition 2.3** as a standalone meta-protocol statement (Theorems 3.1 and 3.2 are proved via a
  self-contained 1-skeleton normal-cone closure and supporting-vector soundness theorem in Lean).
- **The explicit lattices of Sections 3.1 and 3.2, in part:** the proofs of `thm_dim4_43` and `thm_dim5_132` build their lattice pairs from the paper's Gram matrices, and the statements say only that such a pair exists. No declaration states that the paper's $(\Lambda_\star, \Gamma_\star)$ or $(\mathbb{Z}^5, \ker\varphi)$ has that index and width.
- **Section 3.1–3.2 auxiliary remarks** (Hermitian form formula (4), the ideal-norm index of invariant sublattices, integrality of $200000\,Q$, $\lambda_1(\Lambda_\star)^2 = 1$, leading principal minors, $\Gamma = \ker\varphi$ for the surjective $\varphi$, exact $R^2$/$D_{\min}^2$
  equalities, second supporting-direction bound, $f$-vectors, Smith form, and the scan over
  $81{,}400$ index-$43$ sublattices).
- **Leech lattice $\Lambda_{24}$ and Coxeter–Todd lattice $K_{12}$ cases** of Corollary 4.5, the
  $\Lambda_{24}$ cases of Theorem 4.7 ($\mathbb{R}^{26}$) and Corollary 4.8 ($\mathbb{R}^{25}$), and the
  Section 5 remarks on $\mathrm{bcc}$, $E_6^*$, and $\Lambda_{24}$ index floors.
- **Minor prose remarks** in Sections 1, 2, 4 and 5 (equation (1); that $V_0$ is a polytope; the two kinds of same-colored pairs; the free interval of the coset coloring; the search window after Lemma 2.2; the width a last block needs;
  necessity/sufficiency of $\rho \le \sqrt{7/3}$, the horizontal floors $D_{\min} = \sqrt7$, that $H_1$ is a regular hexagon with vertices at distance $1/\sqrt3$,
  the 3-color block failure $6/7 + 1/4 > 1$, and admissibility of $s^* = (\operatorname{diam} V_0 + \lambda_1)^2$ with the rule for advancing it).

## How to Verify

Requires `elan` (which installs the pinned Lean toolchain in `lean-toolchain`), Python 3.9+, and
Ruby 2.6+.

```bash
lake exe cache get
python3 tools/gen_certificates.py --check
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
python3 scripts/validate-zenodo.py
python3 scripts/check-audit-pin.py --require
python3 scripts/check-alignment.py
python3 scripts/lint-claims.py
./scripts/bump-palomar-submission.sh --check
./scripts/check-toolchain-sync.sh
./scripts/check-lemma.sh Solution
./scripts/check-lemma.sh UpperBoundsChromaticNumbers.Basic UpperBoundsChromaticNumbers.main_result_hypotheses_satisfiable
./scripts/check-statements.sh
./scripts/kernels-local.sh
```

## Credit & License

- **Mathematical results:** Leonid L. Ivanov and Nadezhda V. Glushkova,
  *New upper bounds for the chromatic numbers of Euclidean spaces*,
  [arXiv:2609.20436v1](https://arxiv.org/abs/2609.20436v1).
- **Formalization:** David I. Goldstick (`ORCID: 0009-0000-3722-2887`), licensed under
  [Apache-2.0](LICENSE).
