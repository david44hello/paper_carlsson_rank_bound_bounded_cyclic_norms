-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonChow.Defs
public import CarlssonChow.PolyDimension
public import CarlssonChow.HighCodimSmooth
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open MvPolynomial Ideal

universe u

namespace CarlssonChow

/-! # Section 12 (`width4:sec`), Lemma 12.1 (`zero:inter`): Zero-Intersection Lemma

Let `k` be an algebraically closed field, `r ≥ 2`, `W ≅ k^r`, and `m : W → Hom_k(V₀, V₁)`
a `k`-linear map such that `m z : V₀ ↪ V₁` is injective for every `z ∈ W \ {0}`.
Then for every `k`-linear subspace `L ⊆ V₁` of dimension `t < r`, we have `m z (V₀) ∩ L = {0}`
for generic `z ∈ W` (specifically on a nonempty Zariski-open subset `{P ≠ 0} ⊆ W`, and in
particular for some nonzero `z ∈ W`).

We give a self-contained pure commutative-algebra proof via the Segre ideal
`P_Seg ⊂ k[y_{i,j}]`, `homogeneous_ideal_height_sup_span_le`, and Hilbert's Nullstellensatz.
-/

/-- Over an infinite field `k`, any nonzero polynomial `f ∈ k[X_0,…,X_{n-1}]` is nonzero at some
point `x : Fin n → k`. -/
lemma exists_aeval_ne_zero_of_ne_zero {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    ∃ x : Fin n → k, MvPolynomial.aeval x f ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hf (MvPolynomial.funext fun x => by simpa [MvPolynomial.aeval_def] using hall x)

/-- Over an algebraically closed field `k`, every prime ideal `p < irrelevantIdeal k n`
has a nonzero common zero `y : Fin n → k`. -/
lemma exists_nonzero_zeroLocus_of_prime_lt_irrelevantIdeal {k : Type*} [Field k] [IsAlgClosed k]
    {n : ℕ} {p : Ideal (MvPolynomial (Fin n) k)} [p.IsPrime]
    (hp_lt : p < irrelevantIdeal k n) :
    ∃ y : Fin n → k, y ≠ 0 ∧ ∀ f ∈ p, MvPolynomial.aeval y f = 0 := by
  by_contra hall
  push Not at hall
  have hle : irrelevantIdeal k n ≤ p := by
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) p]
    rw [irrelevantIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hy0 : y = 0 := by
      by_contra hne
      obtain ⟨f, hfp, hfne⟩ := hall y hne
      exact hfne (by simpa [MvPolynomial.aeval_def] using hy f hfp)
    subst hy0
    simp
  exact not_le_of_gt hp_lt hle

/-- Coordinate form of Lemma 12.1 (`zero:inter`):
Given `k` algebraically closed, `r ≥ 1`, `t < r`, a bilinear map
`m : (Fin r → k) →ₗ[k] ((Fin a → k) →ₗ[k] (Fin b → k))` such that `m z` is injective for every
`z ≠ 0`, and a `k`-linear subspace `L ⊆ k^b` of dimension `t < r`, there exists a nonzero
polynomial `P ∈ k[z_0,…,z_{r-1}]` such that for EVERY `z : Fin r → k` with `aeval z P ≠ 0`,
`∀ v : Fin a → k, m z v ∈ L → v = 0`. -/
theorem zero_inter_coords {k : Type u} [Field k] [IsAlgClosed k]
    {r a b t : ℕ} (_hr : 1 ≤ r) (htr : t < r)
    (m : (Fin r → k) →ₗ[k] ((Fin a → k) →ₗ[k] (Fin b → k)))
    (hm_inj : ∀ z : Fin r → k, z ≠ 0 → Function.Injective (m z))
    (L : Submodule k (Fin b → k)) (hL : Module.finrank k L = t) :
    ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
      ∀ z : Fin r → k, MvPolynomial.aeval z P ≠ 0 →
        ∀ v : Fin a → k, m z v ∈ L → v = 0 := by
  classical
  -- Trivial case `a = 0`: `V₀ = 0`, take `P = 1`
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨1, one_ne_zero, fun _ _ v _ => Subsingleton.elim v 0⟩
  -- Pick a complement `U` of `L` in `Fin b → k`, with `dim U = b - t`,
  -- and projections `π : k^b → k^{b - t}` (`ker π = L`) and `ψ : k^b → k^t` (`ker π ∩ ker ψ = ⊥`).
  obtain ⟨U, hLU⟩ := Submodule.exists_isCompl L
  have ht_le_b : t ≤ b := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hLU
    rw [hL, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  have hU_dim : Module.finrank k U = b - t := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hLU
    rw [hL, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  let bL : Module.Basis (Fin t) k L := Module.finBasisOfFinrankEq k L hL
  let bU : Module.Basis (Fin (b - t)) k U := Module.finBasisOfFinrankEq k U hU_dim
  let eSplit : (Fin b → k) ≃ₗ[k] (L × U) := (Submodule.prodEquivOfIsCompl L U hLU).symm
  let ψ : (Fin b → k) →ₗ[k] (Fin t → k) :=
    (bL.equivFun.toLinearMap).comp ((LinearMap.fst k L U).comp eSplit.toLinearMap)
  let π : (Fin b → k) →ₗ[k] (Fin (b - t) → k) :=
    (bU.equivFun.toLinearMap).comp ((LinearMap.snd k L U).comp eSplit.toLinearMap)
  have hπ_ker : ∀ w : Fin b → k, π w = 0 ↔ w ∈ L := by
    intro w
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.snd_apply, EmbeddingLike.map_eq_zero_iff]
    have hdecomp : (eSplit w).1.1 + (eSplit w).2.1 = w := by
      have := (Submodule.prodEquivOfIsCompl L U hLU).apply_symm_apply w
      exact this
    constructor
    · intro h2
      rw [← hdecomp, h2, ZeroMemClass.coe_zero, add_zero]
      exact (eSplit w).1.2
    · intro hwL
      have hsub : (eSplit w).2.1 ∈ L ⊓ U := by
        refine ⟨?_, (eSplit w).2.2⟩
        have : (eSplit w).2.1 = w - (eSplit w).1.1 := eq_sub_of_add_eq' hdecomp
        rw [this]
        exact L.sub_mem hwL (eSplit w).1.2
      rw [hLU.inf_eq_bot] at hsub
      exact Subtype.ext (by simpa using hsub)
  have hker_both : ∀ w : Fin b → k, π w = 0 → ψ w = 0 → w = 0 := by
    intro w hπ0 hψ0
    have h1 : (eSplit w).1 = 0 := by
      simpa [ψ] using hψ0
    have h2 : (eSplit w).2 = 0 := by
      simpa [π] using hπ0
    have h0 : eSplit w = 0 := Prod.ext h1 h2
    exact eSplit.injective (by simpa using h0)
  -- Build the `(b - t) × a` polynomial matrix `A` over `k[z_0,…,z_{r-1}]` representing `π ∘ m_z`
  let e_r : Fin r → (Fin r → k) := fun i => Pi.single i 1
  let e_a : Fin a → (Fin a → k) := fun j => Pi.single j 1
  let A_poly : Matrix (Fin (b - t)) (Fin a) (MvPolynomial (Fin r) k) :=
    Matrix.of fun q j => ∑ i : Fin r, MvPolynomial.C (π (m (e_r i) (e_a j)) q) * MvPolynomial.X i
  let K := FractionRing (MvPolynomial (Fin r) k)
  let ιK : MvPolynomial (Fin r) k →+* K := algebraMap (MvPolynomial (Fin r) k) K
  let A_K : Matrix (Fin (b - t)) (Fin a) K := A_poly.map ιK
  -- Evaluate `A_poly` at any `z : Fin r → k`: `(A_poly.map (aeval z)).mulVec v = π (m z v)`!
  have hA_eval : ∀ (z : Fin r → k) (v : Fin a → k) (q : Fin (b - t)),
      ∑ j : Fin a, MvPolynomial.aeval z (A_poly q j) * v j = π (m z v) q := by
    intro z v q
    have hz : z = ∑ i : Fin r, z i • e_r i := by
      ext i'; simp [e_r, Pi.single_apply]
    have hv : v = ∑ j : Fin a, v j • e_a j := by
      ext j'; simp [e_a, Pi.single_apply]
    conv_rhs => rw [hz, hv]
    simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, A_poly, Matrix.of_apply, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  -- KEY CLAIM: `A_K.mulVec` is injective over `K`!
  -- If `A_K.mulVec` is NOT injective, we derive a contradiction via the Segre ideal `P_Seg`!
  have hAK_inj : Function.Injective A_K.mulVec := by
    by_contra hnot_inj
    -- Obtain a nonzero vector `v_K : Fin a → K` with `A_K.mulVec v_K = 0`
    obtain ⟨v_K, hvK_ne, hvK_ker⟩ : ∃ v_K : Fin a → K, v_K ≠ 0 ∧ A_K.mulVec v_K = 0 := by
      by_contra hnone
      push Not at hnone
      apply hnot_inj
      intro u₁ u₂ hu
      have hsub : A_K.mulVec (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
      by_contra hne
      exact hnone (u₁ - u₂) (sub_ne_zero.mpr hne) hsub
    -- Clear denominators to obtain a nonzero polynomial vector `v_p : Fin a → MvPolynomial (Fin r) k`
    choose num den hden hfrac using fun j : Fin a =>
      IsFractionRing.div_surjective (A := MvPolynomial (Fin r) k) (v_K j)
    let D_all : MvPolynomial (Fin r) k := ∏ j : Fin a, den j
    have hD_ne : D_all ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (hden j)
    let v_p : Fin a → MvPolynomial (Fin r) k :=
      fun j => num j * ∏ l ∈ Finset.univ.erase j, den l
    have hvp_eq : ∀ j : Fin a, ιK (v_p j) = ιK D_all * v_K j := by
      intro j
      simp only [v_p, D_all, map_mul, map_prod]
      rw [← hfrac j, ← Finset.mul_prod_erase Finset.univ (fun l => ιK (den l)) (Finset.mem_univ j)]
      have hden_ne : ιK (den j) ≠ 0 := fun h0 =>
        nonZeroDivisors.ne_zero (hden j) (IsFractionRing.injective _ K (by rw [map_zero]; exact h0))
      change ιK (num j) * ∏ x ∈ Finset.univ.erase j, ιK (den x) =
        ιK (den j) * (∏ x ∈ Finset.univ.erase j, ιK (den x)) * (ιK (num j) / ιK (den j))
      field_simp [hden_ne]
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin a, v_p j₀ ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin a, v_K j₀ ≠ 0 := Function.ne_iff.mp hvK_ne
      refine ⟨j₀, fun h0 => ?_⟩
      have h1 := hvp_eq j₀
      rw [h0, map_zero] at h1
      have hD_K : ιK D_all ≠ 0 := fun hd =>
        hD_ne (IsFractionRing.injective _ K (by simpa [ιK] using hd))
      exact mul_ne_zero hD_K hj₀ h1.symm
    have hvp_ker : ∀ q : Fin (b - t), ∑ j : Fin a, A_poly q j * v_p j = 0 := by
      intro q
      apply IsFractionRing.injective (MvPolynomial (Fin r) k) K
      rw [map_zero, map_sum]
      have hterm : ∀ j : Fin a, ιK (A_poly q j * v_p j) = ιK D_all * (A_K q j * v_K j) := by
        intro j
        rw [map_mul, hvp_eq j]
        change A_K q j * (ιK D_all * v_K j) = ιK D_all * (A_K q j * v_K j)
        ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
      have hq := congrFun hvK_ker q
      change ∑ j : Fin a, A_K q j * v_K j = 0 at hq
      rw [hq, mul_zero]
    -- NOW THE SEGRE IDEAL PROOF!
    -- Reindex `Fin r × Fin a ≃ Fin (r * a)`
    let eRA : Fin r × Fin a ≃ Fin (r * a) := finProdFinEquiv
    let σ : MvPolynomial (Fin (r * a)) k →ₐ[k] Polynomial (MvPolynomial (Fin r) k) :=
      MvPolynomial.aeval fun idx : Fin (r * a) =>
        Polynomial.C (MvPolynomial.X (eRA.symm idx).1 * v_p (eRA.symm idx).2) * Polynomial.X
    let P_Seg : Ideal (MvPolynomial (Fin (r * a)) k) := RingHom.ker σ.toRingHom
    have hPSeg_prime : P_Seg.IsPrime := RingHom.ker_isPrime σ.toRingHom
    -- Step 1: `σ` sends homogeneous degree-`D` polynomials to `C (...) * Polynomial.X ^ D`
    have hσ_homog : ∀ {D : ℕ} {g : MvPolynomial (Fin (r * a)) k}, g.IsHomogeneous D →
        ∃ c : MvPolynomial (Fin r) k, σ g = Polynomial.C c * Polynomial.X ^ D := by
      intro D g hg
      have hg_sum := MvPolynomial.as_sum g
      have hmon : ∀ s ∈ g.support, ∃ c : MvPolynomial (Fin r) k,
          σ (MvPolynomial.monomial s (g.coeff s)) = Polynomial.C c * Polynomial.X ^ D := by
        intro s hs
        have hs_deg : ∑ idx : Fin (r * a), s idx = D := by
          have := hg (MvPolynomial.mem_support_iff.mp hs)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
        refine ⟨MvPolynomial.C (g.coeff s) *
            ∏ idx : Fin (r * a), (MvPolynomial.X (eRA.symm idx).1 * v_p (eRA.symm idx).2) ^ s idx, ?_⟩
        rw [MvPolynomial.monomial_eq, map_mul]
        have hC : σ (MvPolynomial.C (g.coeff s)) = Polynomial.C (MvPolynomial.C (g.coeff s)) := by
          simp [σ]
        rw [hC]
        simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_pow, σ,
          MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          hs_deg, Polynomial.C_mul]
        ring
      choose c hc using hmon
      refine ⟨∑ s ∈ g.support.attach, c s.1 s.2, ?_⟩
      conv_lhs => rw [hg_sum, map_sum]
      rw [map_sum, Finset.sum_mul, ← Finset.sum_attach g.support]
      exact Finset.sum_congr rfl fun s _ => hc s.1 s.2
    -- Hence `P_Seg` is a homogeneous ideal!
    have hPSeg_hom : IsHomogeneousIdeal P_Seg := by
      intro g hg n
      have hsum := MvPolynomial.sum_homogeneousComponent g
      have h0 : σ g = 0 := hg
      have hcoeff0 : (σ g).coeff n = 0 := by rw [h0]; simp
      rw [← hsum, map_sum] at hcoeff0
      rw [show (∑ x ∈ Finset.range (g.totalDegree + 1),
          σ (MvPolynomial.homogeneousComponent x g)).coeff n =
          ∑ x ∈ Finset.range (g.totalDegree + 1),
          (σ (MvPolynomial.homogeneousComponent x g)).coeff n from
        map_sum (Polynomial.lcoeff (MvPolynomial (Fin r) k) n) _ _] at hcoeff0
      choose c hc using fun d => hσ_homog (MvPolynomial.homogeneousComponent_isHomogeneous d g)
      change σ (MvPolynomial.homogeneousComponent n g) = 0
      by_cases hn : n ∈ Finset.range (g.totalDegree + 1)
      · have hterm : ∀ d ∈ Finset.range (g.totalDegree + 1),
            (σ (MvPolynomial.homogeneousComponent d g)).coeff n = if d = n then c d else 0 := by
          intro d _
          rw [hc d, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hdn : d = n
          · subst hdn; simp
          · simp [hdn, Ne.symm hdn]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ n] at hcoeff0
        simp only [hn, ↓reduceIte] at hcoeff0
        rw [hc n, hcoeff0, map_zero, zero_mul]
      · have hgt : g.totalDegree < n := by simp only [Finset.mem_range, not_lt] at hn; omega
        rw [MvPolynomial.homogeneousComponent_eq_zero n g hgt, map_zero]
    -- Step 2: `P_Seg.height ≤ r * a - r` via `r` algebraically independent elements `σ(X(i, j₀))`!
    have hPSeg_ht : P_Seg.height ≤ ((r * a - r : ℕ) : ℕ∞) := by
      let R_Seg := MvPolynomial (Fin (r * a)) k ⧸ P_Seg
      have _ : IsDomain R_Seg := Ideal.Quotient.isDomain P_Seg
      let K_Seg := FractionRing R_Seg
      let ξ : Fin r → K_Seg := fun i =>
        algebraMap R_Seg K_Seg (Ideal.Quotient.mk P_Seg (MvPolynomial.X (eRA (i, j₀))))
      have hξ_indep : AlgebraicIndependent k ξ := by
        rw [algebraicIndependent_iff]
        intro F hF
        let emb : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin (r * a)) k :=
          MvPolynomial.aeval fun i : Fin r => MvPolynomial.X (eRA (i, j₀))
        have hF_in_PSeg : emb F ∈ P_Seg := by
          have hev : MvPolynomial.aeval ξ F =
              algebraMap R_Seg K_Seg (Ideal.Quotient.mk P_Seg (emb F)) := by
            have hcomp : MvPolynomial.aeval ξ =
                ((IsScalarTower.toAlgHom k R_Seg K_Seg).comp (Ideal.Quotient.mkₐ k P_Seg)).comp emb := by
              refine MvPolynomial.algHom_ext fun i => ?_
              simp [emb, ξ]
              rfl
            exact AlgHom.congr_fun hcomp F
          rw [hev] at hF
          exact (Ideal.Quotient.eq_zero_iff_mem).mp
            (IsFractionRing.injective R_Seg K_Seg (by rw [map_zero]; exact hF))
        have hemb_hom : ∀ {d : ℕ} {G : MvPolynomial (Fin r) k}, G.IsHomogeneous d →
            (emb G).IsHomogeneous d := by
          intro d G hG
          rw [G.as_sum, map_sum]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
          have hs_deg : ∑ i : Fin r, s i = d := by
            have := hG (MvPolynomial.mem_support_iff.mp hs)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          rw [MvPolynomial.monomial_eq, map_mul]
          have hC : (emb (MvPolynomial.C (G.coeff s))).IsHomogeneous 0 := by
            simpa [emb] using MvPolynomial.isHomogeneous_C (Fin (r * a)) (G.coeff s)
          have hprod : (emb (s.prod fun i e => MvPolynomial.X i ^ e)).IsHomogeneous d := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, ← hs_deg]
            have hgen : ∀ t : Finset (Fin r),
                (∏ i ∈ t, emb (MvPolynomial.X i ^ s i)).IsHomogeneous (∑ i ∈ t, s i) := by
              intro t
              induction t using Finset.induction_on with
              | empty =>
                simp only [Finset.prod_empty, Finset.sum_empty]
                exact MvPolynomial.isHomogeneous_one (Fin (r * a)) k
              | insert a t ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha]
                have ha1 : (emb (MvPolynomial.X a ^ s a)).IsHomogeneous (s a) := by
                  rw [map_pow]
                  simpa [emb] using (MvPolynomial.isHomogeneous_X k (eRA (a, j₀))).pow (s a)
                exact ha1.mul ih
            exact hgen Finset.univ
          simpa using hC.mul hprod
        have hF_zero : ∀ D, MvPolynomial.homogeneousComponent D F = 0 := by
          intro D
          have hFD_hom : (MvPolynomial.homogeneousComponent D F).IsHomogeneous D :=
            MvPolynomial.homogeneousComponent_isHomogeneous D F
          have hemb_comp : MvPolynomial.homogeneousComponent D (emb F) =
              emb (MvPolynomial.homogeneousComponent D F) := by
            have hsum := MvPolynomial.sum_homogeneousComponent F
            have h1 : emb F = ∑ d ∈ Finset.range (F.totalDegree + 1),
                emb (MvPolynomial.homogeneousComponent d F) := by
              conv_lhs => rw [← hsum]
              rw [map_sum]
            rw [h1, map_sum]
            have hterm : ∀ d ∈ Finset.range (F.totalDegree + 1),
                MvPolynomial.homogeneousComponent D (emb (MvPolynomial.homogeneousComponent d F)) =
                if d = D then emb (MvPolynomial.homogeneousComponent d F) else 0 := by
              intro d _
              have hhom : (emb (MvPolynomial.homogeneousComponent d F)).IsHomogeneous d :=
                hemb_hom (MvPolynomial.homogeneousComponent_isHomogeneous d F)
              rw [homogeneousComponent_of_isHomogeneous hhom]
              by_cases hdD : d = D
              · subst hdD; simp
              · simp [hdD, Ne.symm hdD]
            rw [Finset.sum_congr rfl hterm]
            by_cases hD : D ∈ Finset.range (F.totalDegree + 1)
            · rw [Finset.sum_ite_eq' _ D]; simp [hD]
            · rw [Finset.sum_eq_zero]
              · have hgt : F.totalDegree < D := by simp only [Finset.mem_range, not_lt] at hD; omega
                rw [MvPolynomial.homogeneousComponent_eq_zero D F hgt, map_zero]
              · intro d hd; have : d ≠ D := fun h => hD (h ▸ hd); simp [this]
          have hFD_in : emb (MvPolynomial.homogeneousComponent D F) ∈ P_Seg := by
            rw [← hemb_comp]; exact hPSeg_hom (emb F) hF_in_PSeg D
          have hσ_emb : ∀ G : MvPolynomial (Fin r) k, G.IsHomogeneous D →
              σ (emb G) = Polynomial.C (G * (v_p j₀) ^ D) * Polynomial.X ^ D := by
            intro G hG
            have hG_sum := MvPolynomial.as_sum G
            conv_lhs => rw [hG_sum, map_sum, map_sum]
            conv_rhs => rw [hG_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs_deg : ∑ i : Fin r, s i = D := by
              have := hG (MvPolynomial.mem_support_iff.mp hs)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
            rw [MvPolynomial.monomial_eq, map_mul, map_mul]
            have hC : σ (emb (MvPolynomial.C (G.coeff s))) =
                Polynomial.C (MvPolynomial.C (G.coeff s)) := by
              simp [emb, σ]
            rw [hC]
            simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_pow, emb, σ,
              MvPolynomial.aeval_X, Equiv.symm_apply_apply, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, hs_deg, Polynomial.C_mul]
            ring
          have h0 : σ (emb (MvPolynomial.homogeneousComponent D F)) = 0 := hFD_in
          rw [hσ_emb _ hFD_hom] at h0
          have hc0 := congrArg (fun p : Polynomial (MvPolynomial (Fin r) k) => p.coeff D) h0
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
            Polynomial.coeff_zero] at hc0
          exact (mul_eq_zero.mp hc0).resolve_right (pow_ne_zero D hj₀_ne)
        rw [← MvPolynomial.sum_homogeneousComponent F]
        exact Finset.sum_eq_zero fun D _ => hF_zero D
      have htr_ge : (r : Cardinal.{u}) ≤ Algebra.trdeg k K_Seg := by
        have h := hξ_indep.lift_cardinalMk_le_trdeg
        simpa using h
      rw [trdeg_fractionRing_mvPolynomial_quotient k (r * a) P_Seg] at htr_ge
      norm_cast at htr_ge
      obtain ⟨hPSeg_le, hPSeg_coe⟩ := mvPolynomial_prime_height_le P_Seg
      rw [← hPSeg_coe]
      norm_cast
      have hra : r ≤ r * a := Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero ha0)
      omega
    -- Step 3: Add the `t` linear forms `W_ℓ` representing `ψ (m z v)`
    let W_form : Fin t → MvPolynomial (Fin (r * a)) k := fun ℓ =>
      ∑ idx : Fin (r * a),
        MvPolynomial.C (ψ (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) ℓ) *
          MvPolynomial.X idx
    have hW_in_irr : ∀ ℓ : Fin t, W_form ℓ ∈ irrelevantIdeal k (r * a) := fun ℓ =>
      Ideal.sum_mem _ fun idx _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨idx, rfl⟩)
    let J_all : Ideal (MvPolynomial (Fin (r * a)) k) :=
      P_Seg ⊔ Ideal.span (Set.range W_form)
    have hJall_hom : IsHomogeneousIdeal J_all := by
      have hW_hom : IsHomogeneousIdeal (Ideal.span (Set.range W_form)) := by
        refine isHomogeneousIdeal_span ?_
        rintro _ ⟨ℓ, rfl⟩
        refine ⟨1, MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ => ?_⟩
        simpa using (MvPolynomial.isHomogeneous_C (Fin (r * a)) _).mul
          (MvPolynomial.isHomogeneous_X k idx)
      intro f hf n
      rw [Submodule.mem_sup] at hf
      obtain ⟨u, hu, v, hv, rfl⟩ := hf
      rw [map_add]
      exact Submodule.add_mem_sup (hPSeg_hom u hu n) (hW_hom v hv n)
    have hJall_ht_lt : J_all.height < ((r * a : ℕ) : ℕ∞) := by
      have hbound := homogeneous_ideal_height_sup_span_le (K := k) (h := r * a)
        P_Seg hPSeg_hom hPSeg_prime.ne_top
        (Finset.univ.image W_form)
        (by rintro x hx; obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hx; exact hW_in_irr ℓ)
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hbound
      have hcard : ((Finset.univ.image W_form).card : ℕ∞) ≤ (t : ℕ∞) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp)
      have hle : J_all.height ≤ ((r * a - r : ℕ) : ℕ∞) + (t : ℕ∞) :=
        le_trans hbound (add_le_add hPSeg_ht hcard)
      have hra : r ≤ r * a := Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero ha0)
      have hlt_nat : (r * a - r) + t < r * a := by omega
      exact lt_of_le_of_lt hle (by exact_mod_cast hlt_nat)
    have hJall_ne_top : J_all ≠ ⊤ := by
      intro htop; rw [htop, Ideal.height_top] at hJall_ht_lt; exact not_top_lt hJall_ht_lt
    -- Pick a minimal prime `Q` over `J_all` with `Q.height = J_all.height < r * a`
    obtain ⟨Q, hQ_min, hQ_ht⟩ := exists_minimalPrime_height_eq J_all hJall_ne_top
    have hQ_prime : Q.IsPrime := hQ_min.1.1
    have hJall_le_Q : J_all ≤ Q := hQ_min.1.2
    have hQ_hom : IsHomogeneousIdeal Q := mem_minimalPrimes_isHomogeneous hJall_hom hQ_min
    have hQ_lt : Q < irrelevantIdeal k (r * a) :=
      lt_irrelevantIdeal_of_isHomogeneous_height_lt hQ_hom (hQ_ht.symm ▸ hJall_ht_lt)
    -- Step 4: Nullstellensatz gives a nonzero point `y_star : Fin (r * a) → k` vanishing on `Q`!
    obtain ⟨y_star, hy_ne, hy_van⟩ := exists_nonzero_zeroLocus_of_prime_lt_irrelevantIdeal hQ_lt
    obtain ⟨idx₁, hidx₁_ne⟩ : ∃ idx₁ : Fin (r * a), y_star idx₁ ≠ 0 := Function.ne_iff.mp hy_ne
    let i₁ : Fin r := (eRA.symm idx₁).1
    let j₁ : Fin a := (eRA.symm idx₁).2
    -- Every 2x2 minor `X(i,j)*X(i₁,j₁) - X(i,j₁)*X(i₁,j)` lies in `P_Seg ≤ Q`!
    have hrank1 : ∀ (i : Fin r) (j : Fin a),
        y_star (eRA (i, j)) * y_star (eRA (i₁, j₁)) =
        y_star (eRA (i, j₁)) * y_star (eRA (i₁, j)) := by
      intro i j
      let minor : MvPolynomial (Fin (r * a)) k :=
        MvPolynomial.X (eRA (i, j)) * MvPolynomial.X (eRA (i₁, j₁)) -
        MvPolynomial.X (eRA (i, j₁)) * MvPolynomial.X (eRA (i₁, j))
      have hmin_in : minor ∈ P_Seg := by
        change σ minor = 0
        simp only [minor, map_sub, map_mul, σ, MvPolynomial.aeval_X, Equiv.symm_apply_apply]
        ring
      have h0 := hy_van minor (hJall_le_Q (Ideal.mem_sup_left hmin_in))
      simp only [minor, map_sub, map_mul, MvPolynomial.aeval_X] at h0
      exact sub_eq_zero.mp h0
    let z_star : Fin r → k := fun i => y_star (eRA (i, j₁))
    let v_star : Fin a → k := fun j => y_star (eRA (i₁, j)) / y_star idx₁
    have hidx₁_eq : eRA (i₁, j₁) = idx₁ := eRA.apply_symm_apply idx₁
    have hz_ne : z_star ≠ 0 := fun h0 => by
      have := congrFun h0 i₁
      simp only [z_star, hidx₁_eq, Pi.zero_apply] at this
      exact hidx₁_ne this
    have hv_ne : v_star ≠ 0 := fun h0 => by
      have := congrFun h0 j₁
      simp only [v_star, hidx₁_eq, div_self hidx₁_ne, Pi.zero_apply] at this
      exact one_ne_zero this
    have hy_factor : ∀ idx : Fin (r * a),
        y_star idx = z_star (eRA.symm idx).1 * v_star (eRA.symm idx).2 := by
      intro idx
      set i := (eRA.symm idx).1
      set j := (eRA.symm idx).2
      have h1 := hrank1 i j
      rw [hidx₁_eq, eRA.apply_symm_apply idx] at h1
      dsimp only [z_star, v_star]
      rw [mul_div_assoc', eq_div_iff hidx₁_ne]
      exact h1
    -- Check `π (m z_star v_star) = 0` (from `P_Seg ≤ Q`)!
    have hπ_zero : π (m z_star v_star) = 0 := by
      ext q
      let L_q : MvPolynomial (Fin (r * a)) k :=
        ∑ idx : Fin (r * a),
          MvPolynomial.C (π (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) q) *
            MvPolynomial.X idx
      have hLq_in : L_q ∈ P_Seg := by
        change σ L_q = 0
        simp only [L_q, map_sum, map_mul]
        have hC : ∀ c : k, σ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c => by
          simp [σ]
        have hX : ∀ idx : Fin (r * a), σ (MvPolynomial.X idx) =
            Polynomial.C (MvPolynomial.X (eRA.symm idx).1 * v_p (eRA.symm idx).2) * Polynomial.X := fun idx => by
          simp [σ]
        have hterm : ∀ idx : Fin (r * a),
            σ (MvPolynomial.C (π (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) q)) *
              σ (MvPolynomial.X idx) =
            Polynomial.C (MvPolynomial.C (π (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) q) *
              (MvPolynomial.X (eRA.symm idx).1 * v_p (eRA.symm idx).2)) * Polynomial.X := by
          intro idx
          rw [hC, hX, ← mul_assoc, ← Polynomial.C_mul]
        rw [Finset.sum_congr rfl (fun idx _ => hterm idx), ← Finset.sum_mul, ← map_sum]
        have hsum0 : ∑ idx : Fin (r * a),
            MvPolynomial.C (π (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) q) *
              (MvPolynomial.X (eRA.symm idx).1 * v_p (eRA.symm idx).2) = 0 := by
          rw [← eRA.sum_comp (fun idx : Fin (r * a) =>
            MvPolynomial.C (π (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) q) *
              (MvPolynomial.X (eRA.symm idx).1 * v_p (eRA.symm idx).2))]
          simp only [Equiv.symm_apply_apply]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          have hinner : ∀ j : Fin a,
              ∑ i : Fin r, MvPolynomial.C (π (m (e_r i) (e_a j)) q) *
                (MvPolynomial.X i * v_p j) = A_poly q j * v_p j := by
            intro j
            simp only [A_poly, Matrix.of_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [Finset.sum_congr rfl (fun j _ => hinner j)]
          exact hvp_ker q
        rw [hsum0, map_zero, zero_mul]
      have h0 := hy_van L_q (hJall_le_Q (Ideal.mem_sup_left hLq_in))
      simp only [L_q, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at h0
      have heval : π (m z_star v_star) q =
          ∑ idx : Fin (r * a),
            π (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) q * y_star idx := by
        rw [← hA_eval z_star v_star q]
        rw [← eRA.sum_comp (fun idx : Fin (r * a) =>
          π (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) q * y_star idx)]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [A_poly, Matrix.of_apply, map_sum, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy_factor (eRA (i, j)), Equiv.symm_apply_apply]
        ring
      rw [heval]
      simpa using h0
    -- Check `ψ (m z_star v_star) = 0` (from `W_form ℓ ∈ J_all ≤ Q`)!
    have hψ_zero : ψ (m z_star v_star) = 0 := by
      ext ℓ
      have h0 := hy_van (W_form ℓ) (hJall_le_Q (Ideal.mem_sup_right (Ideal.subset_span ⟨ℓ, rfl⟩)))
      simp only [W_form, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at h0
      have heval : ψ (m z_star v_star) ℓ =
          ∑ idx : Fin (r * a),
            ψ (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) ℓ * y_star idx := by
        have hz : z_star = ∑ i : Fin r, z_star i • e_r i := by
          ext i'; simp [e_r, Pi.single_apply]
        have hv : v_star = ∑ j : Fin a, v_star j • e_a j := by
          ext j'; simp [e_a, Pi.single_apply]
        conv_lhs => rw [hz, hv]
        simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← eRA.sum_comp (fun idx : Fin (r * a) =>
          ψ (m (e_r (eRA.symm idx).1) (e_a (eRA.symm idx).2)) ℓ * y_star idx)]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hy_factor (eRA (i, j)), Equiv.symm_apply_apply]
        ring
      rw [heval]
      simpa using h0
    -- Contradiction: `m z_star v_star = 0` with `z_star ≠ 0` and `v_star ≠ 0`!
    have hm0 : m z_star v_star = 0 := hker_both _ hπ_zero hψ_zero
    exact hv_ne (hm_inj z_star hz_ne (by simpa using hm0))
  -- Since `A_K.mulVec` is injective over `K`, the row span of `A_K` is ALL of `Fin a → K` (dim `a`)!
  have hrow_rank : Module.finrank K (Submodule.span K (Set.range (fun q : Fin (b - t) => A_K q))) = a := by
    have hrow_top : Submodule.span K (Set.range (fun q : Fin (b - t) => A_K q)) = ⊤ := by
      by_contra hne_top
      -- Pick a nonzero linear functional `φ : (Fin a → K) →ₗ[K] K` killing the row span!
      let S_rows := Submodule.span K (Set.range (fun q : Fin (b - t) => A_K q))
      obtain ⟨w, hw_not⟩ : ∃ w : Fin a → K, w ∉ S_rows := by
        by_contra hall
        push Not at hall
        exact hne_top (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨C, hSC⟩ := Submodule.exists_isCompl S_rows
      let eSC : (Fin a → K) ≃ₗ[K] (S_rows × C) := (Submodule.prodEquivOfIsCompl S_rows C hSC).symm
      have hwC_ne : (eSC w).2 ≠ 0 := by
        intro h0
        apply hw_not
        have hdecomp : (eSC w).1.1 + (eSC w).2.1 = w :=
          (Submodule.prodEquivOfIsCompl S_rows C hSC).apply_symm_apply w
        rw [← hdecomp, h0, ZeroMemClass.coe_zero, add_zero]
        exact (eSC w).1.2
      let spanC : Submodule K C := Submodule.span K {(eSC w).2}
      let f0 : spanC →ₗ[K] K :=
        (LinearEquiv.toSpanNonzeroSingleton K C (eSC w).2 hwC_ne).symm.toLinearMap
      obtain ⟨πC, hπC⟩ := f0.exists_extend
      let φ : (Fin a → K) →ₗ[K] K := πC.comp ((LinearMap.snd K S_rows C).comp eSC.toLinearMap)
      let v : Fin a → K := fun j => φ (Pi.single j 1)
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hφw : φ w = 1 := by
          change πC (eSC w).2 = 1
          have hmem : (eSC w).2 ∈ spanC := Submodule.subset_span (Set.mem_singleton _)
          have h1 := LinearMap.congr_fun hπC ⟨(eSC w).2, hmem⟩
          simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
          rw [h1]
          have heq : (⟨(eSC w).2, hmem⟩ : spanC) =
              LinearEquiv.toSpanNonzeroSingleton K C (eSC w).2 hwC_ne 1 := by ext; simp
          rw [heq]; exact LinearEquiv.symm_apply_apply _ 1
        have hw_sum : w = ∑ j : Fin a, w j • Pi.single (M := fun _ : Fin a => K) j (1 : K) := by
          ext j; simp [Pi.single_apply]
        have h0 : φ w = 0 := by
          conv_lhs => rw [hw_sum]
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, smul_eq_mul]
          have hj : v j = 0 := congrFun hv0 j
          change w j * v j = 0
          rw [hj, mul_zero]
        rw [hφw] at h0; exact one_ne_zero h0
      have hmul0 : A_K.mulVec v = 0 := by
        ext q
        change ∑ j : Fin a, A_K q j * φ (Pi.single j 1) = 0
        have hrow_sum : A_K q = ∑ j : Fin a, A_K q j • Pi.single (M := fun _ : Fin a => K) j (1 : K) := by
          ext j; simp [Pi.single_apply]
        have hφ_row : φ (A_K q) = 0 := by
          have hmem : A_K q ∈ S_rows := Submodule.subset_span ⟨q, rfl⟩
          have h2 : (eSC (A_K q)).2 = 0 := by
            have hdecomp : (eSC (A_K q)).1.1 + (eSC (A_K q)).2.1 = A_K q :=
              (Submodule.prodEquivOfIsCompl S_rows C hSC).apply_symm_apply (A_K q)
            have hsub : (eSC (A_K q)).2.1 ∈ S_rows ⊓ C :=
              ⟨by rw [show (eSC (A_K q)).2.1 = A_K q - (eSC (A_K q)).1.1 from eq_sub_of_add_eq' hdecomp];
                  exact S_rows.sub_mem hmem (eSC (A_K q)).1.2, (eSC (A_K q)).2.2⟩
            rw [hSC.inf_eq_bot] at hsub
            exact Subtype.ext (by simpa using hsub)
          change πC (eSC (A_K q)).2 = 0
          rw [h2, map_zero]
        rw [← hφ_row]
        conv_rhs => rw [hrow_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      exact hv_ne (hAK_inj (by simpa using hmul0))
    rw [hrow_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  -- Pick `a` linearly independent rows `row : Fin a → Fin (b - t)` of `A_K`
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ :=
    exists_linearIndependent K (Set.range (fun q : Fin (b - t) => A_K q))
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = a := by
    have hfr := finrank_span_set_eq_card (s := s) hs_indep
    rw [hs_span, hrow_rank] at hfr
    rw [← Set.toFinset_card s]
    exact hfr.symm
  let eS : Fin a ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  choose row hrow using fun α : Fin a => hs_sub (eS α).2
  let B_poly : Matrix (Fin a) (Fin a) (MvPolynomial (Fin r) k) := A_poly.submatrix row id
  let P : MvPolynomial (Fin r) k := B_poly.det
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hBK_det0 : (B_poly.map ιK).det = 0 := by
      rw [show B_poly.map ιK = ιK.mapMatrix B_poly from rfl, ← RingHom.map_det]
      change ιK P = 0
      rw [hP0, map_zero]
    have hrows_indep : LinearIndependent K (fun α : Fin a => (B_poly.map ιK) α) := by
      have h1 : LinearIndependent K (fun α : Fin a => (eS α).1) :=
        hs_indep.comp (fun α => eS α) eS.injective
      have h2 : (fun α : Fin a => (B_poly.map ιK) α) = (fun α : Fin a => (eS α).1) := by
        ext α j
        change A_K (row α) j = (eS α).1 j
        exact congrFun (hrow α) j
      rw [h2]; exact h1
    have hdetT : (B_poly.map ιK).transpose.det = 0 := by
      rw [Matrix.det_transpose]; exact hBK_det0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hlin0 : ∑ α : Fin a, c α • (B_poly.map ιK) α = 0 := by
      ext j
      have hj := congrFun hc_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hj]
      refine Finset.sum_congr rfl fun α _ => mul_comm _ _
    have hc0 := Fintype.linearIndependent_iff.mp hrows_indep c hlin0
    exact hc_ne (funext hc0)
  refine ⟨P, hP_ne, fun z hzP v hvL => ?_⟩
  have hπ0 : π (m z v) = 0 := (hπ_ker _).mpr hvL
  have hBz_det : (B_poly.map (MvPolynomial.aeval z)).det ≠ 0 := by
    rw [show B_poly.map (MvPolynomial.aeval z) = (MvPolynomial.aeval z).toRingHom.mapMatrix B_poly from rfl,
      ← RingHom.map_det]
    exact hzP
  have hBz_mul : (B_poly.map (MvPolynomial.aeval z)).mulVec v = 0 := by
    ext α
    change ∑ j : Fin a, MvPolynomial.aeval z (A_poly (row α) j) * v j = 0
    rw [hA_eval z v (row α), hπ0, Pi.zero_apply]
  exact Matrix.eq_zero_of_mulVec_eq_zero hBz_det hBz_mul

/-- **Lemma 12.1 (`zero:inter`)**: Coordinate-free statement.

Let `k` be an algebraically closed field, `r ≥ 2`, `W` a `k`-vector space of dimension `r`,
and `m : W →ₗ[k] (V₀ →ₗ[k] V₁)` a `k`-linear map such that `m z` is injective for every `z ≠ 0`.
Then for every `k`-linear subspace `L ⊆ V₁` of dimension `t < r`, there exists a nonzero
`z ∈ W` (indeed, a nonempty Zariski-open subset of `W`) such that `m z (V₀) ∩ L = {0}`. -/
theorem zero_inter {k : Type u} [Field k] [IsAlgClosed k]
    {W V₀ V₁ : Type u}
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    [AddCommGroup V₀] [Module k V₀] [Module.Finite k V₀]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    {r t : ℕ} (hr : 2 ≤ r) (hW : Module.finrank k W = r)
    (m : W →ₗ[k] (V₀ →ₗ[k] V₁))
    (hm_inj : ∀ z : W, z ≠ 0 → Function.Injective (m z))
    (L : Submodule k V₁) (hL : Module.finrank k L = t) (htr : t < r) :
    ∃ z : W, z ≠ 0 ∧ ∀ v : V₀, m z v ∈ L → v = 0 := by
  let a := Module.finrank k V₀
  let b := Module.finrank k V₁
  let eW : W ≃ₗ[k] (Fin r → k) := (Module.finBasisOfFinrankEq k W hW).equivFun
  let eV0 : V₀ ≃ₗ[k] (Fin a → k) := (Module.finBasis k V₀).equivFun
  let eV1 : V₁ ≃ₗ[k] (Fin b → k) := (Module.finBasis k V₁).equivFun
  let m' : (Fin r → k) →ₗ[k] ((Fin a → k) →ₗ[k] (Fin b → k)) :=
    { toFun := fun z => (eV1.toLinearMap.comp (m (eW.symm z))).comp eV0.symm.toLinearMap
      map_add' := fun z₁ z₂ => by ext v; simp [map_add]
      map_smul' := fun c z => by ext v; simp [map_smul] }
  have hm'_inj : ∀ z : Fin r → k, z ≠ 0 → Function.Injective (m' z) := by
    intro z hz
    have hzw : eW.symm z ≠ 0 := fun h0 => hz (eW.symm.injective (by simpa using h0))
    exact eV1.injective.comp ((hm_inj (eW.symm z) hzw).comp eV0.symm.injective)
  let L' : Submodule k (Fin b → k) := L.map eV1.toLinearMap
  have hL' : Module.finrank k L' = t := by
    rw [LinearEquiv.finrank_map_eq eV1 L, hL]
  obtain ⟨P, hP_ne, hP_good⟩ := zero_inter_coords (by omega) htr m' hm'_inj L' hL'
  -- Also multiply by `X 0` so the chosen point is guaranteed nonzero!
  let P' : MvPolynomial (Fin r) k := MvPolynomial.X ⟨0, by omega⟩ * P
  have hP'_ne : P' ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) hP_ne
  obtain ⟨z, hzP'⟩ := exists_aeval_ne_zero_of_ne_zero hP'_ne
  rw [map_mul, MvPolynomial.aeval_X] at hzP'
  have hz0 : z ⟨0, by omega⟩ ≠ 0 := left_ne_zero_of_mul hzP'
  have hzP : MvPolynomial.aeval z P ≠ 0 := right_ne_zero_of_mul hzP'
  refine ⟨eW.symm z, fun h0 => hz0 ?_, fun v hv => ?_⟩
  · have hz_eq : z = 0 := eW.symm.injective (by simpa using h0)
    simp [hz_eq]
  · have hv' : m' z (eV0 v) ∈ L' := by
      refine ⟨m (eW.symm z) v, hv, ?_⟩
      simp [m']
    have h0 := hP_good z hzP (eV0 v) hv'
    exact eV0.injective (by simpa using h0)

end CarlssonChow
