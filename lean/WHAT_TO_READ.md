# Commutative-algebra and geometric foundations for Carlsson's rank conjecture

Dave Goel · Version 1 partial formalization (Theorem 9.1(a)–(b), Lemma 12.1, Theorem 14.1(b), Lemma 15.1, Theorem 15.2, Remark 15.3)

The comments on the fourteen compared results state their hypotheses. Comments on helper results give short descriptions and may omit hypotheses. The Lean statement below each comment gives the exact claim.

## Exact scope and external hypotheses

This is a **partial formalization** covering 14 compared declarations (14 mapped rows across 7 numbered results of [CLAIM_MAP.tsv](CLAIM_MAP.tsv)):

1. **Proved in full with no external theorem hypotheses (13 compared declarations):**
   - Theorem 9.1(a), polynomial/irreducibility part (`univ_fact_schmidt_rank`, `univ_fact_Q_irreducible`, `univ_fact_P_irreducible`).
   - Theorem 9.1(b), high-codimension regularity (`univ_fact_regular_codim`).
   - Lemma 12.1 (`zero_inter_coords`, `zero_inter`).
   - Theorem 14.1(b) (`serre_height_formula`).
   - Lemma 15.1 (`proj_span`).
   - Theorem 15.2 (`sing_codim`, `sing_codim_baseChange`, `sing_codim_subspace`, `sing_codim_universalPolyQ`).
   - Remark 15.3 (`pdiv_sharp`).
2. **Proved modulo one explicitly cited published theorem (1 compared declaration):**
   - Theorem 9.1(b), graded UFD and codimension-2 complete intersection (`univ_fact_graded_ufd_and_ci`): takes Grothendieck’s parafactoriality conclusion (SGA 2, Exp. XI, Cor. 3.14: `UniqueFactorizationMonoid A_loc` for the localization `A_loc` of `A_0 = R_0/(Q_y|_V)` at the irrelevant maximal ideal `m_0`) as an explicit typed hypothesis. The preceding compared theorem `univ_fact_regular_codim` independently establishes the prerequisites that `A_0` is a hypersurface domain regular in codimension `≤ 3` whenever `r - c - s ≥ 5`.
3. **Outside the scope of this package:**
   - The scheme-theoretic `Pic(Ω_0) = ℤ/(D_n ℤ)` conclusion of Theorem 9.1(a) and the codimension-2 degree divisibility and `CH^2` isomorphism of Theorem 9.1(b).
   - All Borel spectral sequence, derived-category, Chow-ring, Weak Lefschetz, Chern class, and topological Carlsson rank theorems (Sections 3–8, 9(c), 10–11, 12.2, 13, 14.1(a), 16–20).

## Proof architecture by module

### Shared definitions and polynomial dimension toolkit

- [Defs.lean](CarlssonChow/Defs.lean) defines the Steenrod reduced power homomorphism `totalSteenrod`, `steenrodPower`, `IsSteenrodInvariant`, `IsHomogeneousIdeal`, `linearSubspaceExtension`, `serreMaxLinearDim`, `irrelevantIdeal`, `genericCoord`, `restrictFormToSubspace`, `universalPolyP`, `universalPolyQ`, `universalHypersurfaceRing`, `universalIrrelevantIdeal`, `jacobianIdeal`, `genericLinearForm`, and `pdivSharpForms`.
- [PolyDimension.lean](CarlssonChow/PolyDimension.lean) establishes Krull dimension and catenarity properties of `MvPolynomial (Fin h) K`, homogeneity of minimal primes of homogeneous ideals, the homogeneous height-plus-span bound `homogeneous_ideal_height_sup_span_le`, transcendence degree of `FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)` over `k`, and derivation lifting (`exists_derivations_full_rank_of_prime`) over any perfect field `k` via separating transcendence bases.

### Theorem 14.1(b) · Elementary Serre height formula ([SerreHeight.lean](CarlssonChow/SerreHeight.lean))

The proof formalizes the paper’s elementary characteristic-`p` argument directly over `𝔽_p` and `AlgebraicClosure (ZMod p)`:
1. Every proper homogeneous `𝒜_p`-invariant ideal `I ⊂ 𝔽_p[t_1, …, t_h]` extends to `I_K` in `𝔽̄_p[t_1, …, t_h]` without changing height (`height_map_algebraicClosure`).
2. Any minimal prime `P` of `I_K` of minimal height is both homogeneous and invariant under the extended total Steenrod homomorphism `t_i ↦ t_i + u t_i^p`.
3. Every `x ∈ V(P)` has its Frobenius orbit span `W_x = span_{𝔽̄_p}\{x, x^{(p)}, x^{(p^2)}, …\}` contained in `V(P)` by factoring additive polynomials into compositions of `T + u T^p` over `𝔽̄_p`, and Frobenius-invariant subspaces of `𝔽̄_p^h` descend to `𝔽_p`-subspaces `L ⊆ 𝔽_p^h` (`frobenius_invariant_subspace_descent`).
4. By Hilbert’s Nullstellensatz and primality of `P`, `P` equals the vanishing ideal of `L ⊗_{𝔽_p} 𝔽̄_p` for one such `L`, yielding `ht(I) = h - serreMaxLinearDim p h I`. Concrete non-vacuous witnesses (`serre_witness_bot`, `serre_witness_coordIdeal`) confirm non-vacuity.

### Theorem 9.1(a)–(b) · Universal irreducibility, regularity, and graded UFD ([UniversalFact.lean](CarlssonChow/UniversalFact.lean))

1. Over any perfect field `k` of characteristic `p`, `exists_derivations_full_rank_of_prime` produces `m = N - c` derivations `D_j` of `K = Frac(k[T]/p_Z)` vanishing on `k`, transported along the Frobenius identification `L_0 = K^{1/p} ≃+* K` to derivations of `R_0` killing `F̃_i` and sending `Q_y|_V` to `H_j|_V` with `ht(H_1|_V, …, H_m|_V) ≥ r - c - s`.
2. Applying `D_j` to a `k_0`-term homogeneous decomposition `Q_y|_V = ∑ C_α A_α` forces `(H_1|_V, …, H_m|_V) ⊆ (A_α, C_α)`, giving `r - c - s ≤ 2 k_0` (`univ_fact_schmidt_rank`). Setting `k_0 = 1` gives irreducibility of `Q_y|_V` (`univ_fact_Q_irreducible`), and differentiating a hypothetical factorization of `P_y|_V = (Q_y|_V)^p` gives irreducibility and degree `p d_0` (`univ_fact_P_irreducible`).
3. At any non-regular prime `q` of `A_0 = R_0/(Q_y|_V)`, `Q_y|_V ∈ q^2 R_{0, q}` implies `H_j|_V = D_j(Q_y|_V) ∈ q` for all `j`, forcing `ht(q) ≥ r - c - s - 1` (`univ_fact_regular_codim`).
4. Given `UniqueFactorizationMonoid A_loc` at the irrelevant maximal ideal `m_0` (Grothendieck’s parafactoriality theorem, SGA 2, Exp. XI, Cor. 3.14), lowest-degree homogeneous extraction shows every homogeneous height-1 prime of `A_0` is principal, lifting factoriality from `A_loc` to `A_0` and proving every homogeneous height-2 prime containing `Q_y|_V` is a complete intersection `(Q_y|_V, G)` (`univ_fact_graded_ufd_and_ci`).

### Lemma 12.1 · Generic zero intersection ([ZeroInter.lean](CarlssonChow/ZeroInter.lean))

Forming the Segre incidence ideal `P_Seg` for `m_z(v) ∈ L` in `k[z_0, …, z_{r-1}, v_0, …, v_{a-1}]`, injectivity of `m_z` for all `z ≠ 0` bounds the fibre dimension over `L` and hence bounds the height of the elimination ideal in `k[z]` below `r` via `homogeneous_ideal_height_sup_span_le` and Hilbert’s Nullstellensatz, producing a nonzero polynomial `P ∈ k[z]` whose non-vanishing locus satisfies `m_z(k^a) ∩ L = {0}` (`zero_inter_coords`, `zero_inter`).

### Lemma 15.1, Theorem 15.2, and Remark 15.3 · High-codimension smoothness ([HighCodimSmooth.lean](CarlssonChow/HighCodimSmooth.lean))

1. **Lemma 15.1 (`proj_span`)**: homogenization of the `m` rational relations over `k_0(Ŵ)` yields `m` homogeneous equations of positive degrees whose common vanishing locus on `W` forces all `F_j` to vanish (comparing degrees strictly below `D`), bounding `ht(p_W ⊔ span(F)) ≤ ht(p_W) + m` and preserving `< irrelevantIdeal`.
2. **Equation (15.1) (`jac_strat`) & Theorem 15.2 (`sing_codim*`)**: when `(d_0 : k) ≠ 0`, Euler’s identity combined with `proj_span` stratifies the Jacobian rank loci of `F`, and a transcendence-degree tower argument bounds the height of `jacobianIdeal Q_y` from below by `r - c` (over `K`, any extension `L/K`, any `k`-subspace `V_0`, and in the characteristic-`p` `universalPolyQ` formulation over `K` and `AlgebraicClosure K`).
3. **Remark 15.3 (`pdiv_sharp`)**: explicit computation on `F_i = y_i^p + x_1^{p-1} z_i` verifies `ht(F) = r` while every partial derivative of `Q_y` lies in the height-2 ideal `(x_1, ∑ t_i^{1/p} y_i)` (over `AlgebraicClosure K`, and in a height-2 prime already over `K`).

### Supporting algebraic and combinatorial modules (not compared as full topological theorems)

- [CyclicPerfect.lean](CarlssonChow/CyclicPerfect.lean) proves the minimal-free-model inequality lemma (`der_family_part_c`, taking a minimal bounded free `K[t]/(t^p)`-model and retraction homotopy as explicit inputs), the local-ring determinant retraction lemma (`isUnit_det_of_congr_one_mod_maximalIdeal`), and Frobenius algebra self-duality `Λ ≅ Hom_S(Λ, S)` (`frobenius_pairing_equiv`).
- [ArithBounds.lean](CarlssonChow/ArithBounds.lean) proves the combinatorial minimax formula (`choice_main_minimax`), exterior-algebra divisibility (`two_pow_dvd_finrank_of_free_over_exterior`), and the Section 18 arithmetic bounds for `M(B, p)`, `R(B)`, and logarithmic norm-rank growth.

These supporting modules compile cleanly with zero `sorry` and standard axioms only; the corresponding numbered topological theorems in Sections 3, 4, 5, and 18 are recorded as `not formalized` in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Verification

Lean 4.37.1 checks all proofs and Comparator verifies that all 14 compared declarations match [RegistryChallenge.lean](RegistryChallenge.lean). The [audit](AUDIT.md) records the kernel axioms reported by Lean for every compared declaration.
