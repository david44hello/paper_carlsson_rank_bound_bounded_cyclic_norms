<!-- LIVE-LINKS-START -->
**Lean 4 checked all proofs. Comparator matched all 14 compared declarations to their standalone Lean statements. nanoda checked the exported proof terms.**

**Partial formalization.** Of the 43 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) (14 mapped comparison rows covering 7 numbered results and 29 unmapped rows), this package proves Lemma 12.1, Theorem 14.1(b), Lemma 15.1, Theorem 15.2, and Remark 15.3 in full, and proves the polynomial irreducibility, regularity, graded UFD, and codimension-2 complete intersection statements of Theorem 9.1(a)–(b). The remaining 29 unmapped rows—including the Borel spectral sequence, Chow-ring isomorphisms, Chern class bounds, and the topological Carlsson rank theorems (Theorems 6.3, 10.2, 11.2, 16.1, 18.1, 19.1, 20.1, Corollary 20.2)—and the scheme-theoretic `Pic` and `CH^2` conclusions of Theorem 9.1(a)–(b) are outside the comparison scope of this package.

All 14 compared proofs add no custom Lean axioms: 13 assume only the hypotheses stated in the paper and no external theorems. One proof (`CarlssonChow.univ_fact_graded_ufd_and_ci`, part of Theorem 9.1(b)) takes Grothendieck’s parafactoriality conclusion (SGA 2, Exp. XI, Cor. 3.14: factoriality of the local hypersurface ring `A_0` localized at the irrelevant maximal ideal `m_0`) as an explicit typed hypothesis (`UniqueFactorizationMonoid A_loc`).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified all 14 compared proofs and supporting modules. | Passed |
| Comparator | All 14 compared theorems match their standalone Lean statements. | Passed |
| nanoda | Independent kernel checked the exported proof terms. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_carlsson_rank_bound_bounded_cyclic_norms/
<!-- LIVE-LINKS-END -->

# Commutative-algebra and geometric foundations for Carlsson's rank conjecture

Dave Goel · [Higher-Codimension Chow Obstructions Settle Arbitrary-Block Cases of Carlsson's (1986) Rank Conjecture](https://doi.org/10.5281/zenodo.25821280)

The [claim map](CLAIM_MAP.tsv) tracks all 43 rows from Sections 3–20 of version 1 of the paper (14 mapped comparison rows across Theorem 9.1(a)–(b), Lemma 12.1, Theorem 14.1(b), Lemma 15.1, Theorem 15.2, and Remark 15.3, and 29 unmapped rows).

Theorem numbers as in version 1 of the paper.

## Formalized and compared results (14 declarations across 7 numbered results)

### Theorem 9.1(a) · Schmidt rank and universal irreducibility (polynomial part)

Over any perfect field `k` of prime characteristic `p`, let `F_0, …, F_{N-1} ∈ k[u_0, …, u_{h-1}]` be homogeneous forms of degree `d_0 ≥ 1` generating an ideal of height at least `r`, let `p_Z ⊂ k[T_0, …, T_{N-1}]` be a prime of height `c`, let `K = Frac(k[T] / p_Z)`, and let `V ⊆ K^h` be a `K`-subspace of codimension `s = h - e`.

- `CarlssonChow.univ_fact_schmidt_rank`: whenever `r - c - s > 2 k_0`, the Frobenius-root polynomial `Q_y|_V` cannot be written as `∑_{α=1}^{k_0} C_α A_α` with homogeneous `A_α, C_α` of positive degrees.
- `CarlssonChow.univ_fact_Q_irreducible`: whenever `r - c - s ≥ 3`, `Q_y|_V` is irreducible in `R_0`.
- `CarlssonChow.univ_fact_P_irreducible`: whenever `r - c - s ≥ 3`, `P_y|_V` is irreducible in `K[ξ]` of total degree `p d_0`.

The scheme-theoretic Picard group corollary `Pic(Ω_0) = ℤ / (D_n ℤ)` is outside this package.

### Theorem 9.1(b) · Universal regularity, graded UFD, and codimension-2 complete intersection (algebraic part)

- `CarlssonChow.univ_fact_regular_codim`: unconditionally for `r - c - s ≥ 5`, the hypersurface coordinate ring `A_0 = R_0 / (Q_y|_V)` is an integral domain and `A_{0, q}` is a regular local ring at every prime `q` of height at most `r - c - s - 2` (in particular regular in codimension `≤ 3`).
- `CarlssonChow.univ_fact_graded_ufd_and_ci`: for `r - c - s ≥ 5`, the irrelevant ideal `m_0 ⊂ A_0` is prime, and taking Grothendieck’s parafactoriality conclusion (SGA 2, Exp. XI, Cor. 3.14: `UniqueFactorizationMonoid A_loc` for the localization `A_loc` of `A_0` at `m_0`) as an explicit typed hypothesis, `A_0` itself is a unique factorization domain and every homogeneous height-2 prime `Q_2 ⊂ R_0` containing `Q_y|_V` is a complete intersection `Q_2 = (Q_y|_V, G)` with `G` homogeneous of positive degree.

The codimension-2 degree divisibility and Chow-ring isomorphism `CH^2(ℙ(V)_K)/D_n → CH^2(Ω_0)/D_n` are outside this package.

### Lemma 12.1 · Generic zero intersection

Over any algebraically closed field `k`, for a linear family `m : W → Hom_k(V_0, V_1)` (`dim W = r`) such that `m_z` is injective for every `z ≠ 0`, and any subspace `L ⊆ V_1` of dimension `t < r`:

- `CarlssonChow.zero_inter_coords`: constructs a nonzero polynomial `P ∈ k[z_0, …, z_{r-1}]` such that `m_z(k^a) ∩ L = {0}` for every `z` in the nonempty Zariski-open set `{P ≠ 0}`.
- `CarlssonChow.zero_inter`: coordinate-free existence of a nonzero `z ∈ W` with `m_z(V_0) ∩ L = {0}` for `r ≥ 2`.

### Theorem 14.1(b) · Elementary Serre height formula

- `CarlssonChow.serre_height_formula`: for any odd prime `p`, any `h`, and any proper homogeneous `𝒜_p`-invariant ideal `I ⊂ 𝔽_p[t_1, …, t_h]` (with `𝒫^1(t_i) = t_i^p` and `𝒫^k(t_i) = 0` for `k ≥ 2`), `ht(I) = h - max { dim_{𝔽_p}(L) : L ⊆ 𝔽_p^h linear, f|_{L ⊗ 𝔽̄_p} ≡ 0 ∀ f ∈ I }`.

### Lemma 15.1, Theorem 15.2, and Remark 15.3 · High-codimension smoothness and sharpness

- `CarlssonChow.proj_span` (Lemma 15.1): over any field `k_0`, if a homogeneous degree-`D` row `F` restricted to `Ŵ` (`p_W < (u_0, …, u_{h-1})`) lies in the `k_0(Ŵ)`-span of `m` rows of polynomials of degrees `< D` and `ht(p_W) + m < h`, then `p_W ⊔ span(F) < (u_0, …, u_{h-1})` and `ht(p_W ⊔ span(F)) ≤ ht(p_W) + m`.
- `CarlssonChow.sing_codim`, `sing_codim_baseChange`, `sing_codim_subspace`, `sing_codim_universalPolyQ` (Theorem 15.2): whenever `(d_0 : k) ≠ 0` (`p ∤ d_0` in characteristic `p`), `ht(F_0, …, F_{N-1}) ≥ r`, and `ht(p_Z) ≤ c < r`, proves `Q_y ≠ 0` and `ht(jacobianIdeal Q_y) ≥ r - c` over `K = k(Z)`, over any extension `L / K` (including `AlgebraicClosure K`), on any `k`-linear subspace `V_0 ⊆ k^h` of codimension `s` (`r - c - s ≥ 1`), and in the characteristic-`p` Frobenius-root `universalPolyQ` form over both `K` and `AlgebraicClosure K`.
- `CarlssonChow.pdiv_sharp` (Remark 15.3): for every odd prime `p ≥ 3`, every field `k` of characteristic `p`, and every `r ≥ 2`, the `r` homogeneous degree-`p` forms `F_i = y_i^p + x_1^{p-1} z_i` in `2r + 1` variables generate an ideal of height `r` while the Jacobian ideal of `Q_y` (for `Z = 𝔸^r_k`) has height at most `2` over both `K` and `AlgebraicClosure K`.

The [standalone statements](RegistryChallenge.lean) give all hypotheses. The [audit](AUDIT.md) lists the kernel axioms used by each proof.

## What to read

- [Defs.lean](CarlssonChow/Defs.lean): shared definitions for all 14 compared statements.
- [PolyDimension.lean](CarlssonChow/PolyDimension.lean): polynomial Krull dimension, catenarity, homogeneous minimal primes, transcendence degree, and derivation lifting.
- [SerreHeight.lean](CarlssonChow/SerreHeight.lean): proof of Theorem 14.1(b) (`serre_height_formula`) and non-vacuous witnesses.
- [UniversalFact.lean](CarlssonChow/UniversalFact.lean): proofs of the algebraic parts of Theorem 9.1(a)–(b) (`univ_fact_*`) and a concrete witness.
- [HighCodimSmooth.lean](CarlssonChow/HighCodimSmooth.lean): proofs of Lemma 15.1 (`proj_span`), Equation (15.1) (`jac_strat`), Theorem 15.2 (`sing_codim*`), Remark 15.3 (`pdiv_sharp`), and a concrete witness.
- [ZeroInter.lean](CarlssonChow/ZeroInter.lean): proofs of Lemma 12.1 (`zero_inter_coords`, `zero_inter`).
- [CyclicPerfect.lean](CarlssonChow/CyclicPerfect.lean) and [ArithBounds.lean](CarlssonChow/ArithBounds.lean): supporting algebraic, combinatorial, and arithmetic lemmas for Sections 3, 4(c), 5, and 18 (not listed as full formalizations of the topological theorems in `CLAIM_MAP.tsv`).
- [Guide](WHAT_TO_READ.md): proof architecture and exact scope notes for every module.

## Reproduce the checks

Use Lean 4.37.1 with the pinned Mathlib revision. Run these commands from this directory, keeping the repository layout intact.

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

The first command verifies the frozen statement checksums, scans the sources, builds the library and challenge modules, and audits the kernel axioms. The last command compares the solution against the standalone statements. The template in `RegistryChallenge.lean` deliberately leaves the 14 compared proofs open; `RegistrySolution.lean` imports `CarlssonChow` and never imports the template.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
