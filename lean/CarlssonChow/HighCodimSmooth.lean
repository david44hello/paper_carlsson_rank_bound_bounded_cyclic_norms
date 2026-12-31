-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonChow.Defs
public import CarlssonChow.PolyDimension
public import CarlssonChow.UniversalFact
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open MvPolynomial Ideal

universe u

namespace CarlssonChow

/-! # Section 15 (`smooth:sec`): Projective-Subvariety Span-Height and High-Codimension Smoothness

This module proves all three formal results of Section 15 of the accompanying paper:
1. **Lemma 15.1 (`proj:span`)**: `proj_span` — projective-subvariety span-height bound.
2. **Theorem 15.2 (`sing:codim`)**: `sing_codim`, `sing_codim_baseChange`,
   `sing_codim_subspace`, and `sing_codim_universalPolyQ` — high-codimension smoothness of
   generic hypersurface sections under `p ∤ d₀` (more generally `(d₀ : k) ≠ 0`), including the
   Jacobian stratification (`jac_strat`).
3. **Remark 15.3 (`pdiv:sharp`)**: `pdiv_sharp` — sharpness of `p ∤ d₀` for every odd prime `p`
   and every `r ≥ 2` via `F_i = y_i^p + x_1^{p-1} z_i` in `2r + 1` variables.
-/

/-! ## Section 1: Transcendence degree, homogeneity, and linear-form ideal height helpers -/

section Helpers

/-- Any `k`-algebra isomorphism between same-universe algebras preserves transcendence degree. -/
lemma trdeg_eq_of_algEquiv' {k : Type*} {A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Algebra.trdeg k A = Algebra.trdeg k B :=
  le_antisymm
    (trdeg_le_of_injective e.toAlgHom e.injective)
    (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)

/-- If an `L`-algebra map `φ : L[X_0,…,X_{h-1}] → K` (into a same-universe field `K`) realizes
`K` as the field of fractions of its image, then `trdeg_L K = h - (ker φ).height.toNat`. -/
lemma trdeg_eq_sub_ker_height_of_div_surjective {L K : Type u} [Field L] [Field K] [Algebra L K]
    {h : ℕ} (φ : MvPolynomial (Fin h) L →ₐ[L] K)
    (hsurj : ∀ z : K, ∃ a b : MvPolynomial (Fin h) L, φ b ≠ 0 ∧ z = φ a / φ b) :
    let P := RingHom.ker φ.toRingHom
    Algebra.trdeg L K = ((h - P.height.toNat : ℕ) : Cardinal.{u}) := by
  intro P
  have hP_prime : P.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let A := MvPolynomial (Fin h) L ⧸ P
  have hA_dom : IsDomain A := Ideal.Quotient.isDomain P
  let ι : A →ₐ[L] K := Ideal.Quotient.liftₐ P φ (fun _ ha => ha)
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : φ f = 0 := hx
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hf
  let eHom : FractionRing A →ₐ[L] K := IsFractionRing.liftAlgHom (g := ι) hι_inj
  have he_surj : Function.Surjective eHom := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := hsurj z
    refine ⟨algebraMap A (FractionRing A) (Ideal.Quotient.mk P a) /
      algebraMap A (FractionRing A) (Ideal.Quotient.mk P b), ?_⟩
    rw [map_div₀]
    change eHom (algebraMap A (FractionRing A) (Ideal.Quotient.mk P a)) /
      eHom (algebraMap A (FractionRing A) (Ideal.Quotient.mk P b)) = φ a / φ b
    have hlift : ∀ x : A, eHom (algebraMap A (FractionRing A) x) = ι x := fun x =>
      IsLocalization.lift_eq (M := nonZeroDivisors A) (g := ι.toRingHom) _ x
    rw [hlift, hlift]
    rfl
  let e : FractionRing A ≃ₐ[L] K := AlgEquiv.ofBijective eHom ⟨eHom.injective, he_surj⟩
  rw [← trdeg_eq_of_algEquiv' e]
  exact trdeg_fractionRing_mvPolynomial_quotient L h P

/-- The transcendence degree of `IntermediateField.adjoin k (Set.range a)` over `k` is at most
`m` for `a : Fin m → K`. -/
lemma trdeg_intermediateField_adjoin_range_le {k : Type*} {K : Type u}
    [Field k] [Field K] [Algebra k K]
    {m : ℕ} (a : Fin m → K) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range a)) ≤ (m : Cardinal.{u}) := by
  let F := IntermediateField.adjoin k (Set.range a)
  let sF : Set F := Set.range (fun i : Fin m =>
    (⟨a i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : F))
  let R : Subalgebra k F := Algebra.adjoin k sF
  have hF_alg : Algebra.IsAlgebraic R F := by
    refine ⟨fun w => ?_⟩
    have hw_mem : w ∈ Subfield.closure (R : Set F) := by
      let S : Subfield K := (Subfield.closure (R : Set F)).map F.val.toRingHom
      have hF_le : F.toSubfield ≤ S := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro y (⟨c, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨algebraMap k F c, Subfield.subset_closure (R.algebraMap_mem c), rfl⟩
        · exact ⟨⟨a i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩,
            Subfield.subset_closure (Algebra.subset_adjoin ⟨i, rfl⟩), rfl⟩
      obtain ⟨w', hw', hval⟩ := hF_le w.2
      have : w' = w := Subtype.ext hval
      rwa [← this]
    rw [Subfield.mem_closure_iff] at hw_mem
    obtain ⟨u, hu, v, hv, huv⟩ := hw_mem
    have hu_mem : u ∈ R := by
      change u ∈ R.toSubring
      rwa [← Subring.closure_eq R.toSubring]
    have hv_mem : v ∈ R := by
      change v ∈ R.toSubring
      rwa [← Subring.closure_eq R.toSubring]
    by_cases hv0 : v = 0
    · rw [hv0, div_zero] at huv
      rw [← huv]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨v, hv_mem⟩ * Polynomial.X - Polynomial.C ⟨u, hu_mem⟩, ?_, ?_⟩
      · intro h0
        have hc := congrArg (fun g : Polynomial R => g.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc
        exact hv0 (congrArg Subtype.val hc)
      · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
        change v * w - u = 0
        rw [← huv, mul_div_cancel₀ _ hv0, sub_self]
  have _ : Algebra.IsAlgebraic (Algebra.adjoin k sF) F := hF_alg
  calc
    Algebra.trdeg k F ≤ Cardinal.mk sF := Algebra.IsAlgebraic.trdeg_le_cardinalMk k sF
    _ ≤ Cardinal.lift.{u} (Cardinal.mk (Fin m)) := by
        simpa [sF] using (Cardinal.mk_range_le_lift
          (f := fun i : Fin m => (⟨a i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : F)))
    _ = (m : Cardinal.{u}) := by simp

/-- The transcendence degree of `FractionRing (Polynomial K)` over `K` is `1`. -/
lemma trdeg_fractionRing_polynomial (K : Type u) [Field K] :
    Algebra.trdeg K (FractionRing (Polynomial K)) = 1 := by
  let e : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  let φ : MvPolynomial (Fin 1) K →ₐ[K] FractionRing (Polynomial K) :=
    (IsScalarTower.toAlgHom K (Polynomial K) (FractionRing (Polynomial K))).comp e.toAlgHom
  have hφ_inj : Function.Injective φ :=
    (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))).comp e.injective
  have hker : RingHom.ker φ.toRingHom = ⊥ := by
    rw [RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    exact hφ_inj (by simpa using hx)
  have hsurj : ∀ z : FractionRing (Polynomial K),
      ∃ a b : MvPolynomial (Fin 1) K, φ b ≠ 0 ∧ z = φ a / φ b := by
    intro z
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) z
    refine ⟨e.symm p, e.symm q, ?_, ?_⟩
    · intro h0
      have h1 : algebraMap (Polynomial K) (FractionRing (Polynomial K)) q = 0 := by
        simpa [φ] using h0
      exact nonZeroDivisors.ne_zero hq
        (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)) (by simpa using h1))
    · simp [φ]
  have htr := trdeg_eq_sub_ker_height_of_div_surjective φ hsurj
  dsimp only at htr
  rw [hker, Ideal.height_bot] at htr
  simpa using htr

/-- For a prime ideal `p` of `k[X_0,…,X_{n-1}]`, `p.height.toNat ≤ n` and `(p.height.toNat : ℕ∞) = p.height`. -/
lemma mvPolynomial_prime_height_le {k : Type*} [Field k] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) k)) [p.IsPrime] :
    p.height.toNat ≤ n ∧ (p.height.toNat : ℕ∞) = p.height := by
  have hcat := mvPolynomial_prime_height_add_ringKrullDim_quotient k n p
  rw [ringKrullDim_quotient_eq_coheight p] at hcat
  have h1 : p.height + Order.coheight (⟨p, ‹_›⟩ : PrimeSpectrum (MvPolynomial (Fin n) k)) = (n : ℕ∞) :=
    WithBot.coe_inj.mp (by simpa using hcat)
  have hne : p.height ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at h1
    exact (ENat.top_ne_natCast n) h1
  have hcoe : (p.height.toNat : ℕ∞) = p.height := ENat.natCast_toNat hne
  have hle : p.height ≤ (n : ℕ∞) := by
    rw [← h1]
    exact le_self_add
  rw [← hcoe] at hle
  exact ⟨Nat.cast_le.mp hle, hcoe⟩

/-- Sum of homogeneous components up to any `M ≥ f.totalDegree` recovers `f`. -/
lemma sum_homogeneousComponent_range {R : Type*} [CommRing R] {h M : ℕ}
    {f : MvPolynomial (Fin h) R} (hdeg : f.totalDegree ≤ M) :
    ∑ n ∈ Finset.range (M + 1), MvPolynomial.homogeneousComponent n f = f := by
  have hsub : Finset.range (f.totalDegree + 1) ⊆ Finset.range (M + 1) :=
    Finset.range_mono (Nat.succ_le_succ hdeg)
  rw [← Finset.sum_subset hsub]
  · exact MvPolynomial.sum_homogeneousComponent f
  · intro n _ hn
    have hgt : f.totalDegree < n := by
      simp only [Finset.mem_range, not_lt] at hn; omega
    exact MvPolynomial.homogeneousComponent_eq_zero n f hgt

/-- `homogeneousComponent n` commutes with `MvPolynomial.map φ`. -/
lemma homogeneousComponent_map_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {h : ℕ} (n : ℕ) (f : MvPolynomial (Fin h) R) :
    MvPolynomial.homogeneousComponent n (MvPolynomial.map φ f) =
      MvPolynomial.map φ (MvPolynomial.homogeneousComponent n f) := by
  ext d
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map]
  split_ifs <;> simp

/-- The coordinate ideal `(X_0, …, X_{m-1})` in `L[X_0, …, X_{N-1}]` (`m ≤ N`) is prime of height `m`. -/
lemma coordIdeal_initial_height {L : Type*} [Field L] {N m : ℕ} (hm : m ≤ N) :
    let J : Ideal (MvPolynomial (Fin N) L) :=
      Ideal.span (Set.range (fun α : Fin m => MvPolynomial.X (Fin.castLE hm α)))
    J.IsPrime ∧ J.height = (m : ℕ∞) := by
  intro J
  let proj : MvPolynomial (Fin N) L →ₐ[L] MvPolynomial (Fin (N - m)) L :=
    MvPolynomial.aeval fun i : Fin N =>
      if hi : i.val < m then 0 else MvPolynomial.X ⟨i.val - m, by omega⟩
  let incl : MvPolynomial (Fin (N - m)) L →ₐ[L] MvPolynomial (Fin N) L :=
    MvPolynomial.aeval fun j : Fin (N - m) => MvPolynomial.X ⟨m + j.val, by omega⟩
  have hpi : proj.comp incl = AlgHom.id L _ := by
    ext j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, incl, proj, aeval_X]
    have hnot : ¬ (m + j.val < m) := by omega
    simp [hnot]
  have hproj_surj : Function.Surjective proj.toRingHom := fun g => ⟨incl g, AlgHom.congr_fun hpi g⟩
  have hker : RingHom.ker proj.toRingHom = J := by
    have hdiff_all : ∀ f : MvPolynomial (Fin N) L, f - incl (proj f) ∈ J := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp [proj, incl]
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact J.add_mem hp hq
      | mul_X p i hp =>
        have hXi : MvPolynomial.X i - incl (proj (MvPolynomial.X i)) ∈ J := by
          simp only [proj, aeval_X]
          split_ifs with hi
          · simp only [map_zero, sub_zero]
            exact Ideal.subset_span ⟨⟨i.val, hi⟩, rfl⟩
          · simp only [incl, aeval_X]
            have heq : (⟨m + (i.val - m), by omega⟩ : Fin N) = i := by ext; dsimp; omega
            rw [heq, sub_self]
            exact J.zero_mem
        have hdecomp : p * MvPolynomial.X i - incl (proj (p * MvPolynomial.X i)) =
            (p - incl (proj p)) * MvPolynomial.X i +
            incl (proj p) * (MvPolynomial.X i - incl (proj (MvPolynomial.X i))) := by
          rw [map_mul, map_mul]; ring
        rw [hdecomp]
        exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ hXi)
    refine le_antisymm ?_ ?_
    · intro f hf
      have hdiff := hdiff_all f
      have hpf : proj f = 0 := hf
      rw [hpf, map_zero, sub_zero] at hdiff
      exact hdiff
    · rw [Ideal.span_le]
      rintro _ ⟨α, rfl⟩
      change proj (MvPolynomial.X (Fin.castLE hm α)) = 0
      simp [proj, α.isLt]
  have hJ_prime : J.IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime proj.toRingHom
  have heq : (MvPolynomial (Fin N) L ⧸ J) ≃+* MvPolynomial (Fin (N - m)) L :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hproj_surj)
  have hdim : ringKrullDim (MvPolynomial (Fin N) L ⧸ J) = ((N - m : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv heq, mvPolynomial_ringKrullDim]
  have hcat := mvPolynomial_prime_height_add_ringKrullDim_quotient L N J
  rw [hdim] at hcat
  have h1 : J.height + ((N - m : ℕ) : ℕ∞) = (N : ℕ∞) :=
    WithBot.coe_inj.mp (by rw [WithBot.coe_add]; exact hcat)
  have hht : J.height = (m : ℕ∞) := by
    obtain ⟨_, hcoe⟩ := mvPolynomial_prime_height_le J
    rw [← hcoe] at h1 ⊢
    norm_cast at h1 ⊢
    omega
  exact ⟨hJ_prime, hht⟩

/-- `m` linearly independent `L`-linear forms in `L[X_0, …, X_{N-1}]` generate a prime ideal of
height `m`. -/
lemma height_span_linearIndependent_linearForms {L : Type*} [Field L] {N m : ℕ}
    (v : Fin m → Fin N → L) (hv : LinearIndependent L v) :
    let linForm : Fin m → MvPolynomial (Fin N) L :=
      fun α => ∑ j : Fin N, MvPolynomial.C (v α j) * MvPolynomial.X j
    (Ideal.span (Set.range linForm)).height = (m : ℕ∞) := by
  classical
  intro linForm
  have hm : m ≤ N := by
    have := hv.fintype_card_le_finrank
    simpa [Module.finrank_pi] using this
  let S : Submodule L (Fin N → L) := Submodule.span L (Set.range v)
  have hS_dim : Module.finrank L S = m := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
  have hW_dim : Module.finrank L W = N - m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hSW
    rw [hS_dim, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  let bS : Module.Basis (Fin m) L S := Module.Basis.span hv
  let bW : Module.Basis (Fin (N - m)) L W := Module.finBasisOfFinrankEq L W hW_dim
  let bAll : Module.Basis (Fin m ⊕ Fin (N - m)) L (Fin N → L) :=
    (bS.prod bW).map (Submodule.prodEquivOfIsCompl S W hSW)
  let eIdx : Fin N ≃ Fin m ⊕ Fin (N - m) :=
    { toFun := fun i =>
        if hi : i.val < m then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - m, by omega⟩
      invFun := fun s => match s with
        | Sum.inl α => Fin.castLE hm α
        | Sum.inr β => ⟨m + β.val, by omega⟩
      left_inv := fun i => by
        dsimp
        split_ifs with hi
        · ext; rfl
        · ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl α => simp [α.isLt]
        | inr β =>
          have hnot : ¬ (m + β.val < m) := by omega
          simp [hnot] }
  let B : Module.Basis (Fin N) L (Fin N → L) := bAll.reindex eIdx.symm
  have hB_left : ∀ α : Fin m, B (Fin.castLE hm α) = v α := by
    intro α
    have hidx : eIdx (Fin.castLE hm α) = Sum.inl α := by simp [eIdx, α.isLt]
    simp only [B, Module.Basis.reindex_apply, Equiv.symm_symm, hidx, bAll,
      Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl]
    change (bS α : Fin N → L) + (0 : W) = v α
    rw [ZeroMemClass.coe_zero, add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hv α)
  let eStd : Module.Basis (Fin N) L (Fin N → L) := Pi.basisFun L (Fin N)
  let linMap : (Fin N → L) ≃ₗ[L] (Fin N → L) := eStd.equiv B (Equiv.refl (Fin N))
  let Φ : MvPolynomial (Fin N) L →ₐ[L] MvPolynomial (Fin N) L :=
    MvPolynomial.aeval fun i : Fin N =>
      ∑ j : Fin N, MvPolynomial.C (linMap (eStd i) j) * MvPolynomial.X j
  let Ψ : MvPolynomial (Fin N) L →ₐ[L] MvPolynomial (Fin N) L :=
    MvPolynomial.aeval fun i : Fin N =>
      ∑ j : Fin N, MvPolynomial.C (linMap.symm (eStd i) j) * MvPolynomial.X j
  have hlin_apply : ∀ (T : (Fin N → L) →ₗ[L] (Fin N → L)) (w : Fin N → L),
      ∑ j : Fin N, MvPolynomial.C (w j) *
        ∑ k : Fin N, MvPolynomial.C (T (eStd j) k) * MvPolynomial.X k =
      ∑ k : Fin N, MvPolynomial.C (T w k) * MvPolynomial.X k := by
    intro T w
    calc
      ∑ j : Fin N, MvPolynomial.C (w j) *
          ∑ k : Fin N, MvPolynomial.C (T (eStd j) k) * MvPolynomial.X k
          = ∑ k : Fin N, (∑ j : Fin N, MvPolynomial.C (w j * T (eStd j) k)) *
              MvPolynomial.X k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul]; ring
      _ = ∑ k : Fin N, MvPolynomial.C (T w k) * MvPolynomial.X k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            rw [← map_sum]
            congr 1
            have hw : w = ∑ j : Fin N, w j • eStd j := by
              ext r; simp [eStd, Pi.basisFun_apply, Pi.single_apply]
            conv_rhs => rw [hw]
            simp [map_sum, map_smul, smul_eq_mul]
  have hΦΨ : Φ.comp Ψ = AlgHom.id L _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, Φ, aeval_X, map_sum, map_mul, aeval_C]
    have hstep := hlin_apply linMap.toLinearMap (linMap.symm (eStd i))
    simp only [LinearEquiv.coe_toLinearMap] at hstep
    rw [MvPolynomial.algebraMap_eq] at *
    have hgoal : ∑ j : Fin N, MvPolynomial.C (linMap.symm (eStd i) j) *
        ∑ k : Fin N, MvPolynomial.C (linMap (eStd j) k) * MvPolynomial.X k = MvPolynomial.X i := by
      rw [hstep, linMap.apply_symm_apply]
      simp [eStd, Pi.basisFun_apply, Pi.single_apply]
    simpa [MvPolynomial.algebraMap_eq] using hgoal
  have hΨΦ : Ψ.comp Φ = AlgHom.id L _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, Φ, aeval_X, map_sum, map_mul, aeval_C]
    have hstep := hlin_apply linMap.symm.toLinearMap (linMap (eStd i))
    simp only [LinearEquiv.coe_toLinearMap] at hstep
    have hgoal : ∑ j : Fin N, MvPolynomial.C (linMap (eStd i) j) *
        ∑ k : Fin N, MvPolynomial.C (linMap.symm (eStd j) k) * MvPolynomial.X k = MvPolynomial.X i := by
      rw [hstep, linMap.symm_apply_apply]
      simp [eStd, Pi.basisFun_apply, Pi.single_apply]
    simpa [MvPolynomial.algebraMap_eq] using hgoal
  let eRing : MvPolynomial (Fin N) L ≃+* MvPolynomial (Fin N) L :=
    (AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ).toRingEquiv
  let J : Ideal (MvPolynomial (Fin N) L) :=
    Ideal.span (Set.range (fun α : Fin m => MvPolynomial.X (Fin.castLE hm α)))
  have hmap : J.map (eRing : MvPolynomial (Fin N) L →+* MvPolynomial (Fin N) L) =
      Ideal.span (Set.range linForm) := by
    rw [Ideal.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨α, rfl⟩
      refine ⟨α, ?_⟩
      change ∑ j : Fin N, MvPolynomial.C (v α j) * MvPolynomial.X j =
        Φ (MvPolynomial.X (Fin.castLE hm α))
      simp [Φ, linMap, hB_left]
    · rintro ⟨α, rfl⟩
      refine ⟨α, ?_⟩
      change Φ (MvPolynomial.X (Fin.castLE hm α)) =
        ∑ j : Fin N, MvPolynomial.C (v α j) * MvPolynomial.X j
      simp [Φ, linMap, hB_left]
  rw [← hmap, ideal_height_map_ringEquiv eRing J]
  exact (coordIdeal_initial_height (L := L) hm).2

/-- The height of the irrelevant maximal ideal `(X_0, …, X_{h-1})` of `K[X_0,…,X_{h-1}]` is `h`. -/
lemma irrelevantIdeal_height (K : Type*) [Field K] (h : ℕ) :
    (irrelevantIdeal K h).height = (h : ℕ∞) := by
  have heq : irrelevantIdeal K h =
      Ideal.span (Set.range (fun α : Fin h => MvPolynomial.X (Fin.castLE le_rfl α))) := rfl
  rw [heq]
  exact (coordIdeal_initial_height (L := K) (le_refl h)).2

/-- Any homogeneous ideal of `K[X_0,…,X_{h-1}]` of height `< h` is strictly contained in
`irrelevantIdeal K h`. -/
lemma lt_irrelevantIdeal_of_isHomogeneous_height_lt {K : Type*} [Field K] {h : ℕ}
    {I : Ideal (MvPolynomial (Fin h) K)} (hI_hom : IsHomogeneousIdeal I)
    (hI_ht : I.height < (h : ℕ∞)) :
    I < irrelevantIdeal K h := by
  have hne_top : I ≠ ⊤ := by
    intro htop; rw [htop, Ideal.height_top] at hI_ht; exact not_top_lt hI_ht
  have hle : I ≤ irrelevantIdeal K h := isHomogeneousIdeal_le_irrelevantIdeal hI_hom hne_top
  refine lt_of_le_of_ne hle fun heq => ?_
  rw [heq, irrelevantIdeal_height] at hI_ht
  exact lt_irrefl _ hI_ht

end Helpers

/-! ## Section 2: Lemma 15.1 (`proj:span`) — Projective-subvariety span-height bound -/

section ProjSpan

/-- Lift variables `X i ↦ X i.succ` from `L[v_1,…,v_h]` into `L[v_0, v_1,…,v_h]`. -/
private def liftVarHom (L : Type*) [CommRing L] (h : ℕ) :
    MvPolynomial (Fin h) L →ₐ[L] MvPolynomial (Fin (h + 1)) L :=
  MvPolynomial.aeval fun i : Fin h => MvPolynomial.X i.succ

/-- Dehomogenization `X 0 ↦ 1, X i.succ ↦ X i` from `L[v_0, v_1,…,v_h]` to `L[v_1,…,v_h]`. -/
private def dehomHom (L : Type*) [CommRing L] (h : ℕ) :
    MvPolynomial (Fin (h + 1)) L →ₐ[L] MvPolynomial (Fin h) L :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin h) L) MvPolynomial.X)

/-- Evaluation at the hyperplane at infinity `v_0 = 0`: `X 0 ↦ 0, X i.succ ↦ X i`. -/
private def evalInfHom (L : Type*) [CommRing L] (h : ℕ) :
    MvPolynomial (Fin (h + 1)) L →ₐ[L] MvPolynomial (Fin h) L :=
  MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin h) L) MvPolynomial.X)

/-- Homogenization of `f ∈ L[v_1,…,v_h]` to degree `M` in `L[v_0, v_1,…,v_h]`. -/
private def homogTo {L : Type*} [CommRing L] {h : ℕ} (M : ℕ)
    (f : MvPolynomial (Fin h) L) : MvPolynomial (Fin (h + 1)) L :=
  ∑ n ∈ Finset.range (M + 1),
    (MvPolynomial.X (0 : Fin (h + 1))) ^ (M - n) *
      liftVarHom L h (MvPolynomial.homogeneousComponent n f)

private lemma liftVarHom_isHomogeneous {L : Type*} [CommRing L] {h d : ℕ}
    {f : MvPolynomial (Fin h) L} (hf : f.IsHomogeneous d) :
    (liftVarHom L h f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs_deg : ∑ i : Fin h, s i = d := by
    have := hf (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : (liftVarHom L h (MvPolynomial.C (f.coeff s))).IsHomogeneous 0 := by
    simpa [liftVarHom] using MvPolynomial.isHomogeneous_C (Fin (h + 1)) (f.coeff s)
  have hprod : (liftVarHom L h (s.prod fun i e => MvPolynomial.X i ^ e)).IsHomogeneous d := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, ← hs_deg]
    have hgen : ∀ t : Finset (Fin h),
        (∏ i ∈ t, liftVarHom L h (MvPolynomial.X i ^ s i)).IsHomogeneous (∑ i ∈ t, s i) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact MvPolynomial.isHomogeneous_one (Fin (h + 1)) L
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha1 : (liftVarHom L h (MvPolynomial.X a ^ s a)).IsHomogeneous (s a) := by
          rw [map_pow]
          simpa [liftVarHom] using (MvPolynomial.isHomogeneous_X L a.succ).pow (s a)
        exact ha1.mul ih
    exact hgen Finset.univ
  simpa using hC.mul hprod

private lemma dehomHom_liftVarHom {L : Type*} [CommRing L] {h : ℕ}
    (f : MvPolynomial (Fin h) L) :
    dehomHom L h (liftVarHom L h f) = f := by
  have hcomp : (dehomHom L h).comp (liftVarHom L h) = AlgHom.id L _ := by
    ext i; simp [dehomHom, liftVarHom]
  exact AlgHom.congr_fun hcomp f

private lemma evalInfHom_liftVarHom {L : Type*} [CommRing L] {h : ℕ}
    (f : MvPolynomial (Fin h) L) :
    evalInfHom L h (liftVarHom L h f) = f := by
  have hcomp : (evalInfHom L h).comp (liftVarHom L h) = AlgHom.id L _ := by
    ext i; simp [evalInfHom, liftVarHom]
  exact AlgHom.congr_fun hcomp f

private lemma ker_evalInfHom (L : Type*) [CommRing L] (h : ℕ) :
    RingHom.ker (evalInfHom L h).toRingHom =
      Ideal.span {MvPolynomial.X (0 : Fin (h + 1))} := by
  have hdiff_all : ∀ f : MvPolynomial (Fin (h + 1)) L,
      f - liftVarHom L h (evalInfHom L h f) ∈ Ideal.span {MvPolynomial.X (0 : Fin (h + 1))} := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [evalInfHom, liftVarHom]
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      have hXi : MvPolynomial.X i - liftVarHom L h (evalInfHom L h (MvPolynomial.X i)) ∈
          Ideal.span {MvPolynomial.X (0 : Fin (h + 1))} := by
        refine Fin.cases ?_ ?_ i
        · simp only [evalInfHom, aeval_X, Fin.cases_zero, map_zero, sub_zero]
          exact Ideal.subset_span (Set.mem_singleton _)
        · intro j
          simp [evalInfHom, liftVarHom]
      have hdecomp : p * MvPolynomial.X i -
          liftVarHom L h (evalInfHom L h (p * MvPolynomial.X i)) =
          (p - liftVarHom L h (evalInfHom L h p)) * MvPolynomial.X i +
          liftVarHom L h (evalInfHom L h p) *
            (MvPolynomial.X i - liftVarHom L h (evalInfHom L h (MvPolynomial.X i))) := by
        rw [map_mul, map_mul]; ring
      rw [hdecomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXi)
  refine le_antisymm ?_ ?_
  · intro f hf
    have hdiff := hdiff_all f
    have hf0 : evalInfHom L h f = 0 := hf
    rw [hf0, map_zero, sub_zero] at hdiff
    exact hdiff
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change evalInfHom L h (MvPolynomial.X 0) = 0
    simp [evalInfHom]

private lemma homogTo_isHomogeneous {L : Type*} [CommRing L] {h : ℕ} (M : ℕ)
    (f : MvPolynomial (Fin h) L) :
    (homogTo M f).IsHomogeneous M := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun n hn => ?_
  have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h1 : ((MvPolynomial.X (R := L) (0 : Fin (h + 1))) ^ (M - n)).IsHomogeneous (M - n) := by
    simpa using (MvPolynomial.isHomogeneous_X L (0 : Fin (h + 1))).pow (M - n)
  have h2 : (liftVarHom L h (MvPolynomial.homogeneousComponent n f)).IsHomogeneous n :=
    liftVarHom_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous n f)
  have hmul := h1.mul h2
  rwa [Nat.sub_add_cancel hnM] at hmul

private lemma dehomHom_homogTo {L : Type*} [CommRing L] {h : ℕ} {M : ℕ}
    {f : MvPolynomial (Fin h) L} (hdeg : f.totalDegree ≤ M) :
    dehomHom L h (homogTo M f) = f := by
  unfold homogTo
  rw [map_sum]
  have hterm : ∀ n ∈ Finset.range (M + 1),
      dehomHom L h ((MvPolynomial.X (0 : Fin (h + 1))) ^ (M - n) *
        liftVarHom L h (MvPolynomial.homogeneousComponent n f)) =
      MvPolynomial.homogeneousComponent n f := by
    intro n _
    rw [map_mul, map_pow, dehomHom_liftVarHom]
    simp [dehomHom]
  rw [Finset.sum_congr rfl hterm]
  exact sum_homogeneousComponent_range hdeg

/-- Abstract-field helper (avoiding any `FractionRing` diamond): if `Q_inf` is a prime of
`L[v_0,…,v_h]` containing `X 0`, then `(Q_inf.comap liftVarHom).height + 1 = Q_inf.height`. -/
private lemma height_comap_liftVarHom_add_one (L : Type*) [Field L] (h : ℕ)
    (Q_inf : Ideal (MvPolynomial (Fin (h + 1)) L)) [Q_inf.IsPrime]
    (hX0 : MvPolynomial.X (0 : Fin (h + 1)) ∈ Q_inf) :
    (Q_inf.comap (liftVarHom L h).toRingHom).height + 1 = Q_inf.height := by
  let I0 : Ideal (MvPolynomial (Fin (h + 1)) L) :=
    Ideal.span {MvPolynomial.X (0 : Fin (h + 1))}
  have hI0_le : I0 ≤ Q_inf := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX0)
  have hI0_pair : I0.IsPrime ∧ I0.height = 1 := by
    have hpair := coordIdeal_initial_height (L := L) (N := h + 1) (m := 1) (Nat.succ_pos h)
    have heq : Ideal.span (Set.range (fun α : Fin 1 =>
        MvPolynomial.X (R := L) (Fin.castLE (Nat.succ_pos h) α))) = I0 := by
      congr 1; ext x; simp [Fin.exists_fin_one, eq_comm]
    rw [heq] at hpair; exact hpair
  have _ : I0.IsPrime := hI0_pair.1
  have hcat := mvPolynomial_prime_height_add_height_quotient L (h + 1) I0 Q_inf hI0_le
  rw [hI0_pair.2] at hcat
  have heval_surj : Function.Surjective (evalInfHom L h).toRingHom :=
    fun g => ⟨liftVarHom L h g, evalInfHom_liftVarHom g⟩
  let eQ : (MvPolynomial (Fin (h + 1)) L ⧸ I0) ≃+* MvPolynomial (Fin h) L :=
    (Ideal.quotEquivOfEq (ker_evalInfHom L h).symm).trans
      (RingHom.quotientKerEquivOfSurjective heval_surj)
  let Q_L : Ideal (MvPolynomial (Fin h) L) := Q_inf.comap (liftVarHom L h).toRingHom
  have hQmap : (Q_inf.map (Ideal.Quotient.mk I0)).map
      (eQ : (MvPolynomial (Fin (h + 1)) L ⧸ I0) →+* MvPolynomial (Fin h) L) = Q_L := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro g hg
      change liftVarHom L h (evalInfHom L h g) ∈ Q_inf
      have hdiff : g - liftVarHom L h (evalInfHom L h g) ∈ I0 := by
        change g - liftVarHom L h (evalInfHom L h g) ∈ Ideal.span {MvPolynomial.X (0 : Fin (h + 1))}
        rw [← ker_evalInfHom L h]
        change evalInfHom L h (g - liftVarHom L h (evalInfHom L h g)) = 0
        rw [map_sub, evalInfHom_liftVarHom, sub_self]
      have hsub : g - (g - liftVarHom L h (evalInfHom L h g)) =
          liftVarHom L h (evalInfHom L h g) := by ring
      rw [← hsub]
      exact Q_inf.sub_mem hg (hI0_le hdiff)
    · intro f hf
      have hmem : liftVarHom L h f ∈ Q_inf := hf
      have heq : eQ (Ideal.Quotient.mk I0 (liftVarHom L h f)) = f :=
        evalInfHom_liftVarHom f
      rw [← heq]
      exact Ideal.mem_map_of_mem (eQ : (MvPolynomial (Fin (h + 1)) L ⧸ I0) →+* MvPolynomial (Fin h) L)
        (Ideal.mem_map_of_mem _ hmem)
  change Q_L.height + 1 = Q_inf.height
  rw [← hQmap, ideal_height_map_ringEquiv eQ (Q_inf.map (Ideal.Quotient.mk I0)), add_comm]
  exact hcat.symm

set_option maxHeartbeats 800000 in
/-- **Lemma 15.1 (`proj:span`)**: Projective-subvariety span-height bound.

Let `k₀` be any field, `p_W ⊂ k₀[u_0,…,u_{h-1}]` a homogeneous prime strictly contained in the
irrelevant maximal ideal (defining a nonempty irreducible projective subvariety
`W ⊆ ℙ^{h-1}_{k₀}` of dimension `h - 1 - ht(p_W)`), and `F_0,…,F_{N-1}` homogeneous forms of
common degree `D ≥ 1`. If the vector `(F_j mod p_W)` in `k₀(Ŵ)^N` lies in the `k₀(Ŵ)`-span of
`m` polynomial rows `A_α` of total degrees `< D`, and `ht(p_W) + m < h` (i.e. `dim W ≥ m`), then
`W ∩ V(F_0,…,F_{N-1})` is nonempty (`p_W ⊔ span(F) < irrelevantIdeal`) and has codimension at
most `ht(p_W) + m` (i.e. `dim(W ∩ V(F)) ≥ dim W - m`). -/
theorem proj_span {k₀ : Type u} [Field k₀] {h N m D : ℕ}
    (p_W : Ideal (MvPolynomial (Fin h) k₀)) [p_W.IsPrime]
    (hpW_hom : IsHomogeneousIdeal p_W)
    (_hpW_lt : p_W < irrelevantIdeal k₀ h)
    (F : Fin N → MvPolynomial (Fin h) k₀)
    (_hD : 1 ≤ D)
    (hF_hom : ∀ j, (F j).IsHomogeneous D)
    (A : Fin m → Fin N → MvPolynomial (Fin h) k₀)
    (hA_deg : ∀ α j, (A α j).totalDegree < D)
    (a : Fin m → FractionRing (MvPolynomial (Fin h) k₀ ⧸ p_W))
    (hspan : ∀ j : Fin N,
      algebraMap (MvPolynomial (Fin h) k₀ ⧸ p_W) (FractionRing (MvPolynomial (Fin h) k₀ ⧸ p_W))
        (Ideal.Quotient.mk p_W (F j)) =
      ∑ α : Fin m, a α *
        algebraMap (MvPolynomial (Fin h) k₀ ⧸ p_W) (FractionRing (MvPolynomial (Fin h) k₀ ⧸ p_W))
          (Ideal.Quotient.mk p_W (A α j)))
    (hm : p_W.height + (m : ℕ∞) < (h : ℕ∞)) :
    p_W ⊔ Ideal.span (Set.range F) < irrelevantIdeal k₀ h ∧
    (p_W ⊔ Ideal.span (Set.range F)).height ≤ p_W.height + (m : ℕ∞) := by
  classical
  have hI_hom : IsHomogeneousIdeal (p_W ⊔ Ideal.span (Set.range F)) := by
    have hF_span_hom : IsHomogeneousIdeal (Ideal.span (Set.range F)) :=
      isHomogeneousIdeal_span (by rintro _ ⟨j, rfl⟩; exact ⟨D, hF_hom j⟩)
    intro f hf n
    rw [Submodule.mem_sup] at hf
    obtain ⟨g, hg, q, hq, rfl⟩ := hf
    rw [map_add]
    exact Submodule.add_mem_sup (hpW_hom g hg n) (hF_span_hom q hq n)
  suffices hht : (p_W ⊔ Ideal.span (Set.range F)).height ≤ p_W.height + (m : ℕ∞) by
    exact ⟨lt_irrelevantIdeal_of_isHomogeneous_height_lt hI_hom (lt_of_le_of_lt hht hm), hht⟩
  let R_W := MvPolynomial (Fin h) k₀ ⧸ p_W
  have _ : IsDomain R_W := Ideal.Quotient.isDomain p_W
  let K_W := FractionRing R_W
  let mk_W : MvPolynomial (Fin h) k₀ →ₐ[k₀] K_W :=
    (IsScalarTower.toAlgHom k₀ R_W K_W).comp (Ideal.Quotient.mkₐ k₀ p_W)
  let L : IntermediateField k₀ K_W := IntermediateField.adjoin k₀ (Set.range a)
  let aL : Fin m → L := fun α => ⟨a α, IntermediateField.subset_adjoin k₀ _ ⟨α, rfl⟩⟩
  -- Step 1: Transcendence degree tower `k₀ ⊆ L ⊆ K_W`
  have htr_KW : Algebra.trdeg k₀ K_W = ((h - p_W.height.toNat : ℕ) : Cardinal.{u}) :=
    trdeg_fractionRing_mvPolynomial_quotient k₀ h p_W
  have htr_L : Algebra.trdeg k₀ L ≤ (m : Cardinal.{u}) :=
    trdeg_intermediateField_adjoin_range_le a
  have htr_tower : Algebra.trdeg k₀ L + Algebra.trdeg L K_W = Algebra.trdeg k₀ K_W :=
    trdeg_add_eq (A := K_W) k₀ L
  -- Step 2: `φ_ev : L[v_1,…,v_h] →ₐ[L] K_W` sending `X i ↦ mk_W (X i)`
  let φ_ev : MvPolynomial (Fin h) L →ₐ[L] K_W :=
    MvPolynomial.aeval (fun i : Fin h => mk_W (MvPolynomial.X i))
  have hφ_map : ∀ f : MvPolynomial (Fin h) k₀,
      φ_ev (MvPolynomial.map (algebraMap k₀ L) f) = mk_W f := by
    intro f
    have hcomp : φ_ev.toRingHom.comp (MvPolynomial.map (algebraMap k₀ L)) = mk_W.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C]
        rw [show φ_ev (MvPolynomial.C (algebraMap k₀ L c)) = algebraMap L K_W (algebraMap k₀ L c) from
          MvPolynomial.aeval_C _ _]
        change algebraMap L K_W (algebraMap k₀ L c) = algebraMap R_W K_W (algebraMap k₀ R_W c)
        exact (IsScalarTower.algebraMap_apply k₀ L K_W c).symm.trans
          (IsScalarTower.algebraMap_apply k₀ R_W K_W c)
      · simp [φ_ev]
    exact RingHom.congr_fun hcomp f
  have hφ_surj : ∀ z : K_W, ∃ x y : MvPolynomial (Fin h) L, φ_ev y ≠ 0 ∧ z = φ_ev x / φ_ev y := by
    intro z
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := R_W) z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
    refine ⟨MvPolynomial.map (algebraMap k₀ L) f, MvPolynomial.map (algebraMap k₀ L) g, ?_, ?_⟩
    · rw [hφ_map]
      intro h0
      have h0' : algebraMap R_W K_W (Ideal.Quotient.mk p_W g) = 0 := h0
      exact nonZeroDivisors.ne_zero hv
        (IsFractionRing.injective R_W K_W (by simpa using h0'))
    · rw [hφ_map, hφ_map]; rfl
  -- Step 3: Projective-closure evaluation `ψ_poly : L[v_0,…,v_h] →ₐ[L] Polynomial K_W`
  let ψ_poly : MvPolynomial (Fin (h + 1)) L →ₐ[L] Polynomial K_W :=
    MvPolynomial.aeval (Fin.cases Polynomial.X
      (fun i : Fin h => Polynomial.C (mk_W (MvPolynomial.X i)) * Polynomial.X))
  let ψ : MvPolynomial (Fin (h + 1)) L →ₐ[L] FractionRing (Polynomial K_W) :=
    (IsScalarTower.toAlgHom L (Polynomial K_W) (FractionRing (Polynomial K_W))).comp ψ_poly
  have hψ_homog : ∀ {d : ℕ} {g : MvPolynomial (Fin (h + 1)) L}, g.IsHomogeneous d →
      ψ_poly g = Polynomial.C (φ_ev (dehomHom L h g)) * Polynomial.X ^ d := by
    intro d g hg
    have hg_sum : g = ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s) :=
      MvPolynomial.as_sum g
    conv_lhs => rw [hg_sum]
    conv_rhs => rw [hg_sum]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_deg : ∑ i : Fin (h + 1), s i = d := by
      have := hg (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul]
    have hC1 : ψ_poly (MvPolynomial.C (g.coeff s)) = Polynomial.C (algebraMap L K_W (g.coeff s)) := by
      simp [ψ_poly]
    have hC2 : φ_ev (dehomHom L h (MvPolynomial.C (g.coeff s))) = algebraMap L K_W (g.coeff s) := by
      simp [dehomHom, φ_ev]
    rw [hC1, hC2, Polynomial.C_mul]
    simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_pow]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [ψ_poly, dehomHom, MvPolynomial.aeval_X, Fin.cases_zero, Fin.cases_succ,
      map_one, one_pow, one_mul, φ_ev, mul_pow, Finset.prod_mul_distrib]
    have hpow : Polynomial.X ^ s 0 * ∏ x : Fin h, Polynomial.X ^ s x.succ =
        (Polynomial.X : Polynomial K_W) ^ d := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← Fin.sum_univ_succ, hs_deg]
    calc
      Polynomial.C (algebraMap L K_W (g.coeff s)) *
          (Polynomial.X ^ s 0 *
            ((∏ x : Fin h, Polynomial.C (mk_W (MvPolynomial.X x)) ^ s x.succ) *
              ∏ x : Fin h, Polynomial.X ^ s x.succ))
          = Polynomial.C (algebraMap L K_W (g.coeff s)) *
              (∏ x : Fin h, Polynomial.C (mk_W (MvPolynomial.X x)) ^ s x.succ) *
              (Polynomial.X ^ s 0 * ∏ x : Fin h, Polynomial.X ^ s x.succ) := by ring
      _ = Polynomial.C (algebraMap L K_W (g.coeff s)) *
              (∏ x : Fin h, Polynomial.C (mk_W (MvPolynomial.X x)) ^ s x.succ) *
              Polynomial.X ^ d := by rw [hpow]
      _ = (Polynomial.C (algebraMap L K_W (g.coeff s)) *
              ∏ x : Fin h, Polynomial.C (mk_W (MvPolynomial.X x)) ^ s x.succ) *
              Polynomial.X ^ d := rfl
  have hψ_coeff : ∀ (g : MvPolynomial (Fin (h + 1)) L) (n : ℕ),
      (ψ_poly g).coeff n = φ_ev (dehomHom L h (MvPolynomial.homogeneousComponent n g)) := by
    intro g n
    have hg_sum : g = ∑ d ∈ Finset.range (g.totalDegree + 1),
        MvPolynomial.homogeneousComponent d g :=
      (MvPolynomial.sum_homogeneousComponent g).symm
    conv_lhs => rw [hg_sum]
    rw [map_sum]
    rw [show (∑ x ∈ Finset.range (g.totalDegree + 1),
        ψ_poly (MvPolynomial.homogeneousComponent x g)).coeff n =
        ∑ x ∈ Finset.range (g.totalDegree + 1),
        (ψ_poly (MvPolynomial.homogeneousComponent x g)).coeff n from
      map_sum (Polynomial.lcoeff K_W n) _ _]
    have hterm : ∀ d ∈ Finset.range (g.totalDegree + 1),
        (ψ_poly (MvPolynomial.homogeneousComponent d g)).coeff n =
        if d = n then φ_ev (dehomHom L h (MvPolynomial.homogeneousComponent d g)) else 0 := by
      intro d _
      rw [hψ_homog (MvPolynomial.homogeneousComponent_isHomogeneous d g),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hdn : d = n
      · subst hdn; simp
      · simp [hdn, Ne.symm hdn]
    rw [Finset.sum_congr rfl hterm]
    by_cases hn : n ∈ Finset.range (g.totalDegree + 1)
    · rw [Finset.sum_ite_eq' _ n]; simp [hn]
    · rw [Finset.sum_eq_zero]
      · have hgt : g.totalDegree < n := by
          simp only [Finset.mem_range, not_lt] at hn; omega
        rw [MvPolynomial.homogeneousComponent_eq_zero n g hgt, map_zero, map_zero]
      · intro d hd
        have hdn : d ≠ n := fun h => hn (h ▸ hd)
        simp [hdn]
  let P_bar : Ideal (MvPolynomial (Fin (h + 1)) L) := RingHom.ker ψ.toRingHom
  have hPbar_prime : P_bar.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  have hPbar_iff : ∀ g, g ∈ P_bar ↔ ψ_poly g = 0 := by
    intro g
    change algebraMap (Polynomial K_W) (FractionRing (Polynomial K_W)) (ψ_poly g) = 0 ↔ _
    constructor
    · intro h0
      exact IsFractionRing.injective (Polynomial K_W) (FractionRing (Polynomial K_W))
        (by simpa using h0)
    · intro h0; simp [h0]
  have hPbar_hom : IsHomogeneousIdeal P_bar := by
    intro g hg n
    rw [hPbar_iff] at hg ⊢
    rw [hψ_homog (MvPolynomial.homogeneousComponent_isHomogeneous n g)]
    have hc : (ψ_poly g).coeff n = 0 := by rw [hg]; simp
    rw [hψ_coeff] at hc
    rw [hc, map_zero, zero_mul]
  -- Step 4: `ψ` realizes `FractionRing (Polynomial K_W)` as fraction field of `im ψ`
  have hψ_poly_rep : ∀ p : Polynomial K_W,
      ∃ a b : MvPolynomial (Fin (h + 1)) L, ψ_poly b ≠ 0 ∧ ψ_poly a = ψ_poly b * p := by
    intro p
    choose num den hden hfrac using fun j : Fin (p.natDegree + 1) => hφ_surj (p.coeff j.val)
    let B : MvPolynomial (Fin h) L := ∏ j : Fin (p.natDegree + 1), den j
    have hB_ne : φ_ev B ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hden j
    let c : Fin (p.natDegree + 1) → MvPolynomial (Fin h) L :=
      fun j => num j * ∏ k ∈ Finset.univ.erase j, den k
    have hc_eq : ∀ j : Fin (p.natDegree + 1), φ_ev (c j) = φ_ev B * p.coeff j.val := by
      intro j
      simp only [c, B, map_mul, map_prod]
      rw [hfrac j, ← Finset.mul_prod_erase Finset.univ (fun k => φ_ev (den k)) (Finset.mem_univ j)]
      field_simp [hden j]
    let M : ℕ := max B.totalDegree (Finset.univ.sup fun j : Fin (p.natDegree + 1) => (c j).totalDegree)
    let b : MvPolynomial (Fin (h + 1)) L := homogTo M B
    let a : MvPolynomial (Fin (h + 1)) L :=
      ∑ j : Fin (p.natDegree + 1),
        (MvPolynomial.X (0 : Fin (h + 1))) ^ j.val * homogTo M (c j)
    have hb_val : ψ_poly b = Polynomial.C (φ_ev B) * Polynomial.X ^ M := by
      rw [hψ_homog (homogTo_isHomogeneous M B), dehomHom_homogTo (le_max_left _ _)]
    have hb_ne : ψ_poly b ≠ 0 := by
      rw [hb_val]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hB_ne) (pow_ne_zero M Polynomial.X_ne_zero)
    refine ⟨a, b, hb_ne, ?_⟩
    rw [hb_val]
    have ha_val : ψ_poly a = Polynomial.C (φ_ev B) * Polynomial.X ^ M * p := by
      simp only [a, map_sum, map_mul, map_pow]
      have hterm : ∀ j : Fin (p.natDegree + 1),
          ψ_poly (MvPolynomial.X 0) ^ j.val * ψ_poly (homogTo M (c j)) =
          Polynomial.C (φ_ev B) * Polynomial.X ^ M * (Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val) := by
        intro j
        have hcj_deg : (c j).totalDegree ≤ M :=
          le_trans (Finset.le_sup (f := fun k => (c k).totalDegree) (Finset.mem_univ j)) (le_max_right _ _)
        rw [hψ_homog (homogTo_isHomogeneous M (c j)), dehomHom_homogTo hcj_deg, hc_eq j,
          Polynomial.C_mul]
        have hX0 : ψ_poly (MvPolynomial.X 0) = Polynomial.X := by simp [ψ_poly]
        rw [hX0]
        ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (p.coeff j) * Polynomial.X ^ j) (p.natDegree + 1)]
      exact (Polynomial.as_sum_range_C_mul_X_pow p).symm
    exact ha_val
  have hψ_surj : ∀ z : FractionRing (Polynomial K_W),
      ∃ a b : MvPolynomial (Fin (h + 1)) L, ψ b ≠ 0 ∧ z = ψ a / ψ b := by
    intro z
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K_W) z
    have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
    obtain ⟨ap, bp, hbp, hap⟩ := hψ_poly_rep p
    obtain ⟨aq, bq, hbq, haq⟩ := hψ_poly_rep q
    have haq_ne : ψ_poly aq ≠ 0 := by rw [haq]; exact mul_ne_zero hbq hq_ne
    refine ⟨ap * bq, bp * aq, ?_, ?_⟩
    · intro h0
      have h1 : ψ_poly (bp * aq) = 0 := (hPbar_iff _).mp h0
      rw [map_mul] at h1
      exact mul_ne_zero hbp haq_ne h1
    · change algebraMap (Polynomial K_W) _ p / algebraMap (Polynomial K_W) _ q =
        algebraMap (Polynomial K_W) _ (ψ_poly (ap * bq)) /
        algebraMap (Polynomial K_W) _ (ψ_poly (bp * aq))
      have hq' : algebraMap (Polynomial K_W) (FractionRing (Polynomial K_W)) q ≠ 0 := fun h0 =>
        hq_ne (IsFractionRing.injective (Polynomial K_W) (FractionRing (Polynomial K_W))
          (by rw [map_zero]; exact h0))
      have hden' : algebraMap (Polynomial K_W) (FractionRing (Polynomial K_W)) (ψ_poly (bp * aq)) ≠ 0 := by
        intro h0
        have h1 : ψ_poly (bp * aq) = 0 :=
          IsFractionRing.injective (Polynomial K_W) (FractionRing (Polynomial K_W))
            (by rw [map_zero]; exact h0)
        rw [map_mul] at h1
        exact mul_ne_zero hbp haq_ne h1
      rw [div_eq_div_iff hq' hden', ← map_mul, ← map_mul]
      congr 1
      rw [map_mul, map_mul, hap, haq]
      ring
  -- Step 5: Compute `P_bar.height` via `trdeg_L Frac(K_W[T]) = trdeg_L K_W + 1`
  have htr_Pbar : Algebra.trdeg L (FractionRing (Polynomial K_W)) =
      (((h + 1) - P_bar.height.toNat : ℕ) : Cardinal.{u}) :=
    trdeg_eq_sub_ker_height_of_div_surjective ψ hψ_surj
  have htr_tower2 : Algebra.trdeg L K_W + Algebra.trdeg K_W (FractionRing (Polynomial K_W)) =
      Algebra.trdeg L (FractionRing (Polynomial K_W)) :=
    trdeg_add_eq (A := FractionRing (Polynomial K_W)) L K_W
  rw [trdeg_fractionRing_polynomial K_W] at htr_tower2
  have hPbar_ht_le : P_bar.height ≤ p_W.height + (m : ℕ∞) := by
    obtain ⟨hpW_le, hpW_coe⟩ := mvPolynomial_prime_height_le p_W
    obtain ⟨hPbar_le, hPbar_coe⟩ := mvPolynomial_prime_height_le P_bar
    have hcard_le : ((h - p_W.height.toNat : ℕ) : Cardinal.{u}) + 1 ≤
        (m : Cardinal.{u}) + (((h + 1) - P_bar.height.toNat : ℕ) : Cardinal.{u}) := by
      calc
        ((h - p_W.height.toNat : ℕ) : Cardinal.{u}) + 1
            = Algebra.trdeg k₀ K_W + 1 := by rw [htr_KW]
        _ = Algebra.trdeg k₀ L + (Algebra.trdeg L K_W + 1) := by rw [← htr_tower, add_assoc]
        _ = Algebra.trdeg k₀ L + Algebra.trdeg L (FractionRing (Polynomial K_W)) := by rw [htr_tower2]
        _ ≤ (m : Cardinal.{u}) + (((h + 1) - P_bar.height.toNat : ℕ) : Cardinal.{u}) := by
            rw [htr_Pbar]; exact add_le_add htr_L le_rfl
    generalize p_W.height.toNat = nw at hpW_le hpW_coe hcard_le
    generalize P_bar.height.toNat = np at hPbar_le hPbar_coe hcard_le
    have hnat_le : (h - nw) + 1 ≤ m + (h + 1 - np) := by
      have h1 : (((h - nw + 1 : ℕ) : Cardinal.{u})) ≤ (((m + (h + 1 - np) : ℕ) : Cardinal.{u})) := by
        simpa [Nat.cast_add] using hcard_le
      exact Nat.cast_le.mp h1
    rw [← hPbar_coe, ← hpW_coe]
    have hnat2 : np ≤ nw + m := by omega
    exact_mod_cast hnat2
  -- Step 6: Pick a minimal prime `Q_inf` over `P_bar ⊔ Ideal.span {X 0}`
  let J_inf : Ideal (MvPolynomial (Fin (h + 1)) L) :=
    P_bar ⊔ Ideal.span {MvPolynomial.X (0 : Fin (h + 1))}
  have hJinf_ne_top : J_inf ≠ ⊤ := by
    have hle : J_inf ≤ irrelevantIdeal L (h + 1) := by
      refine sup_le ?_ ?_
      · exact isHomogeneousIdeal_le_irrelevantIdeal hPbar_hom hPbar_prime.ne_top
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.subset_span ⟨0, rfl⟩
    intro htop
    rw [htop, top_le_iff] at hle
    exact irrelevantIdeal_ne_top (h + 1) hle
  have hJinf_ht : J_inf.height ≤ P_bar.height + 1 := by
    have hbound := homogeneous_ideal_height_sup_span_le (K := L) (h := h + 1)
      P_bar hPbar_hom hPbar_prime.ne_top
      ({MvPolynomial.X (0 : Fin (h + 1))} : Finset (MvPolynomial (Fin (h + 1)) L))
      (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Ideal.subset_span ⟨0, rfl⟩)
    simpa [J_inf] using hbound
  obtain ⟨Q_inf, hQinf_min, hQinf_ht⟩ := exists_minimalPrime_height_eq J_inf hJinf_ne_top
  have hQinf_prime : Q_inf.IsPrime := hQinf_min.1.1
  have hJinf_le_Q : J_inf ≤ Q_inf := hQinf_min.1.2
  have hPbar_le_Q : P_bar ≤ Q_inf := le_trans le_sup_left hJinf_le_Q
  have hX0_le_Q : Ideal.span {MvPolynomial.X (R := L) (0 : Fin (h + 1))} ≤ Q_inf :=
    le_trans le_sup_right hJinf_le_Q
  let Q_L : Ideal (MvPolynomial (Fin h) L) := Q_inf.comap (liftVarHom L h).toRingHom
  have hQL_prime : Q_L.IsPrime := Ideal.IsPrime.comap (liftVarHom L h).toRingHom
  have hQL_ht : Q_L.height + 1 = Q_inf.height :=
    height_comap_liftVarHom_add_one L h Q_inf (hX0_le_Q (Ideal.subset_span (Set.mem_singleton _)))
  -- Step 7: Show `(p_W ⊔ Ideal.span (Set.range F)).map (MvPolynomial.map (algebraMap k₀ L)) ≤ Q_L`
  have hle_QL :
      (p_W ⊔ Ideal.span (Set.range F)).map (MvPolynomial.map (algebraMap k₀ L)) ≤ Q_L := by
    rw [Ideal.map_le_iff_le_comap]
    refine sup_le ?_ ?_
    · intro g hg
      change liftVarHom L h (MvPolynomial.map (algebraMap k₀ L) g) ∈ Q_inf
      have hg_sum : g = ∑ n ∈ Finset.range (g.totalDegree + 1),
          MvPolynomial.homogeneousComponent n g :=
        (MvPolynomial.sum_homogeneousComponent g).symm
      rw [hg_sum, map_sum, map_sum]
      refine Q_inf.sum_mem fun n _ => hPbar_le_Q ?_
      rw [hPbar_iff]
      have hn_mem : MvPolynomial.homogeneousComponent n g ∈ p_W := hpW_hom g hg n
      have hn_hom : (liftVarHom L h (MvPolynomial.map (algebraMap k₀ L)
          (MvPolynomial.homogeneousComponent n g))).IsHomogeneous n :=
        liftVarHom_isHomogeneous ((MvPolynomial.homogeneousComponent_isHomogeneous n g).map _)
      rw [hψ_homog hn_hom, dehomHom_liftVarHom, hφ_map]
      have h0 : mk_W (MvPolynomial.homogeneousComponent n g) = 0 := by
        change algebraMap R_W K_W (Ideal.Quotient.mk p_W (MvPolynomial.homogeneousComponent n g)) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hn_mem, map_zero]
      rw [h0, map_zero, zero_mul]
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change liftVarHom L h (MvPolynomial.map (algebraMap k₀ L) (F j)) ∈ Q_inf
      let H_j : MvPolynomial (Fin (h + 1)) L :=
        liftVarHom L h (MvPolynomial.map (algebraMap k₀ L) (F j)) -
        ∑ α : Fin m, MvPolynomial.C (aL α) *
          homogTo D (MvPolynomial.map (algebraMap k₀ L) (A α j))
      have hH_hom : H_j.IsHomogeneous D := by
        refine (liftVarHom_isHomogeneous ((hF_hom j).map _)).sub ?_
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ => ?_
        simpa using (MvPolynomial.isHomogeneous_C (Fin (h + 1)) (aL α)).mul
          (homogTo_isHomogeneous D _)
      have hA_map_deg : ∀ α : Fin m, (MvPolynomial.map (algebraMap k₀ L) (A α j)).totalDegree < D := by
        intro α
        have hle : (MvPolynomial.map (algebraMap k₀ L) (A α j)).totalDegree ≤ (A α j).totalDegree := by
          unfold MvPolynomial.totalDegree
          exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
        exact lt_of_le_of_lt hle (hA_deg α j)
      have hH_in_Pbar : H_j ∈ P_bar := by
        rw [hPbar_iff, hψ_homog hH_hom]
        have hdehom_H : dehomHom L h H_j =
            MvPolynomial.map (algebraMap k₀ L) (F j) -
            ∑ α : Fin m, MvPolynomial.C (aL α) * MvPolynomial.map (algebraMap k₀ L) (A α j) := by
          simp only [H_j, map_sub, map_sum, map_mul, dehomHom_liftVarHom]
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [show dehomHom L h (MvPolynomial.C (aL α)) = MvPolynomial.C (aL α) from by
            simp [dehomHom]]
          congr 1
          exact dehomHom_homogTo (le_of_lt (hA_map_deg α))
        rw [hdehom_H, map_sub, map_sum, hφ_map]
        have hrhs : ∑ α : Fin m, φ_ev (MvPolynomial.C (aL α) *
            MvPolynomial.map (algebraMap k₀ L) (A α j)) =
            ∑ α : Fin m, a α * mk_W (A α j) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, MvPolynomial.aeval_C, hφ_map]; rfl
        rw [hrhs]
        have h0 : mk_W (F j) - ∑ α : Fin m, a α * mk_W (A α j) = 0 :=
          sub_eq_zero.mpr (hspan j)
        rw [h0, map_zero, zero_mul]
      have htail_in_X0 : ∑ α : Fin m, MvPolynomial.C (aL α) *
          homogTo D (MvPolynomial.map (algebraMap k₀ L) (A α j)) ∈
          Ideal.span {MvPolynomial.X (R := L) (0 : Fin (h + 1))} := by
        refine Ideal.sum_mem _ fun α _ => Ideal.mul_mem_left _ _ ?_
        unfold homogTo
        refine Ideal.sum_mem _ fun n hn => ?_
        have hnD : n ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        by_cases hlt : n < D
        · have hpow : (MvPolynomial.X (R := L) (0 : Fin (h + 1))) ^ (D - n) ∈
              Ideal.span {MvPolynomial.X (R := L) (0 : Fin (h + 1))} := by
            rw [show D - n = (D - n - 1) + 1 by omega, pow_succ]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
          exact Ideal.mul_mem_right _ _ hpow
        · have hn_eq : n = D := by omega
          have hdeg_lt : (MvPolynomial.map (algebraMap k₀ L) (A α j)).totalDegree < n := by
            rw [hn_eq]; exact hA_map_deg α
          rw [MvPolynomial.homogeneousComponent_eq_zero n _ hdeg_lt, map_zero, mul_zero]
          exact Ideal.zero_mem _
      have heq : liftVarHom L h (MvPolynomial.map (algebraMap k₀ L) (F j)) =
          H_j + ∑ α : Fin m, MvPolynomial.C (aL α) *
            homogTo D (MvPolynomial.map (algebraMap k₀ L) (A α j)) := by
        dsimp only [H_j]; ring
      rw [heq]
      exact Q_inf.add_mem (hPbar_le_Q hH_in_Pbar) (hX0_le_Q htail_in_X0)
  -- Step 8: Conclude!
  have hQL_ht_le : Q_L.height ≤ p_W.height + (m : ℕ∞) := by
    have h1 : Q_L.height + 1 ≤ P_bar.height + 1 := by
      rw [hQL_ht, hQinf_ht]; exact hJinf_ht
    have h2 : Q_L.height ≤ P_bar.height := by
      obtain ⟨_, hQL_coe⟩ := mvPolynomial_prime_height_le Q_L
      obtain ⟨_, hPbar_coe⟩ := mvPolynomial_prime_height_le P_bar
      rw [← hQL_coe, ← hPbar_coe] at h1 ⊢
      norm_cast at h1 ⊢
      omega
    exact le_trans h2 hPbar_ht_le
  calc
    (p_W ⊔ Ideal.span (Set.range F)).height
        ≤ ((p_W ⊔ Ideal.span (Set.range F)).map (MvPolynomial.map (algebraMap k₀ L))).height :=
          ideal_height_le_map_fieldHom (algebraMap k₀ L) _
    _ ≤ Q_L.height := Ideal.height_mono hle_QL
    _ ≤ p_W.height + (m : ℕ∞) := hQL_ht_le

end ProjSpan

/-! ## Section 3: Euler's identity and Jacobian rank stratification (`jac:strat`) -/

section JacStrat

/-- **Euler's identity** for homogeneous polynomials: `∑ ℓ, X ℓ * ∂f/∂X_ℓ = d₀ • f`. -/
lemma euler_identity {R : Type*} [CommRing R] {h d₀ : ℕ}
    {f : MvPolynomial (Fin h) R} (hf : f.IsHomogeneous d₀) :
    ∑ ℓ : Fin h, MvPolynomial.X ℓ * MvPolynomial.pderiv ℓ f = (d₀ : R) • f := by
  have hf_sum : f = ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s) :=
    MvPolynomial.as_sum f
  conv_lhs => rw [hf_sum]
  conv_rhs => rw [hf_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_deg : ∑ ℓ : Fin h, s ℓ = d₀ := by
    have := hf (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hterm : ∀ ℓ : Fin h,
      MvPolynomial.X ℓ * MvPolynomial.pderiv ℓ (MvPolynomial.monomial s (f.coeff s)) =
      ((s ℓ : R) • MvPolynomial.monomial s (f.coeff s)) := by
    intro ℓ
    rw [MvPolynomial.pderiv_monomial]
    by_cases h0 : s ℓ = 0
    · simp [h0]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      have hadd : Finsupp.single ℓ 1 + (s - Finsupp.single ℓ 1) = s := by
        ext j
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · simp
      rw [hadd, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun ℓ _ => hterm ℓ), ← Finset.sum_smul]
  congr 1
  rw [← Nat.cast_sum, hs_deg]

/-- Partial derivative of a homogeneous polynomial of degree `d₀` is homogeneous of degree `d₀ - 1`. -/
lemma pderiv_isHomogeneous {R : Type*} [CommRing R] {h d₀ : ℕ}
    {f : MvPolynomial (Fin h) R} (hf : f.IsHomogeneous d₀) (ℓ : Fin h) :
    (MvPolynomial.pderiv ℓ f).IsHomogeneous (d₀ - 1) := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hne : f.coeff (s + Finsupp.single ℓ 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact hs rfl
  have hdeg := hf hne
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hdeg
  omega

lemma pderiv_totalDegree_lt {R : Type*} [CommRing R] {h d₀ : ℕ}
    {f : MvPolynomial (Fin h) R} (hd₀ : 1 ≤ d₀) (hf : f.IsHomogeneous d₀) (ℓ : Fin h) :
    (MvPolynomial.pderiv ℓ f).totalDegree < d₀ := by
  have hle : (MvPolynomial.pderiv ℓ f).totalDegree ≤ d₀ - 1 :=
    (pderiv_isHomogeneous hf ℓ).totalDegree_le
  omega

/-- **Equation (15.1) (`jac:strat`)**: Jacobian rank stratification. -/
theorem jac_strat {k : Type u} [Field k] {N h d₀ r : ℕ}
    (hd₀ : 1 ≤ d₀) (hd₀_ne : (d₀ : k) ≠ 0)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (p_W : Ideal (MvPolynomial (Fin h) k)) [p_W.IsPrime]
    (hpW_hom : IsHomogeneousIdeal p_W)
    (hpW_lt : p_W < irrelevantIdeal k h) :
    let R_W := MvPolynomial (Fin h) k ⧸ p_W
    let K_W := FractionRing R_W
    let mk_W : MvPolynomial (Fin h) k →+* K_W :=
      (algebraMap R_W K_W).comp (Ideal.Quotient.mk p_W)
    let colSpace : Submodule K_W (Fin N → K_W) :=
      Submodule.span K_W (Set.range fun ℓ : Fin h => fun i : Fin N => mk_W (MvPolynomial.pderiv ℓ (F i)))
    (r : ℕ∞) ≤ p_W.height + (Module.finrank K_W colSpace : ℕ∞) := by
  classical
  intro R_W K_W mk_W colSpace
  have _ : IsDomain R_W := Ideal.Quotient.isDomain p_W
  let k₀ := Module.finrank K_W colSpace
  by_cases hlt : p_W.height + (k₀ : ℕ∞) < (h : ℕ∞)
  · let colVec : Fin h → (Fin N → K_W) := fun ℓ i => mk_W (MvPolynomial.pderiv ℓ (F i))
    obtain ⟨s, hs_sub, hs_span, hs_indep⟩ :=
      exists_linearIndependent K_W (Set.range colVec)
    have hs_fin : s.Finite := (Set.finite_range colVec).subset hs_sub
    let _ : Fintype s := hs_fin.fintype
    have hcard_eq : Fintype.card s = k₀ := by
      have hfr : Module.finrank K_W colSpace = Fintype.card s := by
        rw [show colSpace = Submodule.span K_W s from hs_span.symm,
          finrank_span_set_eq_card (s := s) hs_indep]
        exact Set.toFinset_card s
      exact hfr.symm
    let eS : Fin k₀ ≃ s := (Fintype.equivFinOfCardEq hcard_eq).symm
    choose colIdx hcolIdx using fun α : Fin k₀ => hs_sub (eS α).2
    have hF_in_col : (fun i : Fin N => mk_W (F i)) ∈ colSpace := by
      have hd₀_KW : (d₀ : K_W) ≠ 0 := by
        have hmap : (d₀ : K_W) = algebraMap k K_W (d₀ : k) := by simp
        rw [hmap]
        exact fun h0 => hd₀_ne ((RingHom.injective (algebraMap k K_W)) (by simpa using h0))
      have hvec : (fun i : Fin N => mk_W (F i)) =
          ∑ ℓ : Fin h, ((d₀ : K_W)⁻¹ * mk_W (MvPolynomial.X ℓ)) • colVec ℓ := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec]
        have heul := congrArg mk_W (euler_identity (hF_hom i))
        rw [map_sum] at heul
        have heul' : ∑ ℓ : Fin h, mk_W (MvPolynomial.X ℓ) * mk_W (MvPolynomial.pderiv ℓ (F i)) =
            (d₀ : K_W) * mk_W (F i) := by
          have hsmul : mk_W ((d₀ : k) • F i) = (d₀ : K_W) * mk_W (F i) := by
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
            congr 1
            have hCnat : (MvPolynomial.C (d₀ : k) : MvPolynomial (Fin h) k) = (d₀ : MvPolynomial (Fin h) k) :=
              (map_natCast (MvPolynomial.C : k →+* MvPolynomial (Fin h) k) d₀).symm
            rw [hCnat, map_natCast]
          rw [← hsmul, ← heul]
          refine Finset.sum_congr rfl fun ℓ _ => (map_mul mk_W _ _).symm
        calc
          mk_W (F i) = (d₀ : K_W)⁻¹ * ((d₀ : K_W) * mk_W (F i)) := by field_simp [hd₀_KW]
          _ = (d₀ : K_W)⁻¹ * ∑ ℓ : Fin h, mk_W (MvPolynomial.X ℓ) *
                mk_W (MvPolynomial.pderiv ℓ (F i)) := by rw [heul']
          _ = ∑ ℓ : Fin h, (d₀ : K_W)⁻¹ * (mk_W (MvPolynomial.X ℓ) *
                mk_W (MvPolynomial.pderiv ℓ (F i))) := by rw [Finset.mul_sum]
          _ = ∑ ℓ : Fin h, (d₀ : K_W)⁻¹ * mk_W (MvPolynomial.X ℓ) *
                mk_W (MvPolynomial.pderiv ℓ (F i)) := by
              refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [hvec]
      exact Submodule.sum_mem _ fun ℓ _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)
    rw [show colSpace = Submodule.span K_W s from hs_span.symm] at hF_in_col
    have hrange_eq : s = Set.range (fun α : Fin k₀ => colVec (colIdx α)) := by
      ext v
      constructor
      · intro hv
        refine ⟨eS.symm ⟨v, hv⟩, ?_⟩
        simp [hcolIdx]
      · rintro ⟨α, rfl⟩
        change colVec (colIdx α) ∈ s
        rw [hcolIdx α]
        exact (eS α).2
    rw [hrange_eq, Submodule.mem_span_range_iff_exists_fun] at hF_in_col
    obtain ⟨a, ha⟩ := hF_in_col
    have hproj := proj_span p_W hpW_hom hpW_lt F hd₀ hF_hom
      (fun α i => MvPolynomial.pderiv (colIdx α) (F i))
      (fun α i => pderiv_totalDegree_lt hd₀ (hF_hom i) (colIdx α))
      a
      (fun i => by
        have hi := congrFun ha i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec] at hi
        exact hi.symm)
      hlt
    calc
      (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height := hF_ht
      _ ≤ (p_W ⊔ Ideal.span (Set.range F)).height := Ideal.height_mono le_sup_right
      _ ≤ p_W.height + (k₀ : ℕ∞) := hproj.2
  · have hge : (h : ℕ∞) ≤ p_W.height + (k₀ : ℕ∞) := not_lt.mp hlt
    have hF_le_irr : Ideal.span (Set.range F) ≤ irrelevantIdeal k h := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_irrelevantIdeal_iff]
      by_contra hne
      have := hF_hom i hne
      simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at this
      omega
    calc
      (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height := hF_ht
      _ ≤ (irrelevantIdeal k h).height := Ideal.height_mono hF_le_irr
      _ = (h : ℕ∞) := irrelevantIdeal_height k h
      _ ≤ p_W.height + (k₀ : ℕ∞) := hge

end JacStrat

/-! ## Section 4: Theorem 15.2 (`sing:codim`) — High-codimension smoothness -/

section SingCodim

/-- `Q_y = ∑ i, t_i F_i(u)` is nonzero whenever `ht(F_0,…,F_{N-1}) ≥ r > c ≥ ht(p_Z)`. -/
theorem genericLinearForm_ne_zero {k : Type*} [Field k] {N h d₀ r c : ℕ}
    (hd₀ : 1 ≤ d₀)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (hpZ_ht : p_Z.height ≤ (c : ℕ∞))
    (hrc : c < r) :
    genericLinearForm p_Z F ≠ 0 := by
  classical
  intro hQ0
  let S : Submodule k (MvPolynomial (Fin h) k) := Submodule.span k (Set.range F)
  have _ : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range F)
  let m := Module.finrank k S
  let bS : Module.Basis (Fin m) k S := Module.finBasis k S
  have hbS_hom : ∀ α : Fin m, (bS α : MvPolynomial (Fin h) k).IsHomogeneous d₀ := by
    intro α
    have hmem : (bS α : MvPolynomial (Fin h) k) ∈ S := (bS α).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨w, hw⟩ := hmem
    rw [← hw]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa [Algebra.smul_def] using (MvPolynomial.isHomogeneous_C (Fin h) (w i)).mul (hF_hom i)
  have hF_le_bS : Ideal.span (Set.range F) ≤
      Ideal.span (Set.range fun α : Fin m => (bS α : MvPolynomial (Fin h) k)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : F i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hrepr : ∑ α : Fin m, (bS.repr ⟨F i, hi⟩ α) • (bS α : MvPolynomial (Fin h) k) = F i := by
      have h1 := congrArg (Submodule.subtype S) (bS.sum_repr ⟨F i, hi⟩)
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using h1
    rw [← hrepr]
    refine Ideal.sum_mem _ fun α _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α, rfl⟩)
  have hbS_in_irr : ∀ α : Fin m, (bS α : MvPolynomial (Fin h) k) ∈ irrelevantIdeal k h := by
    intro α
    rw [mem_irrelevantIdeal_iff]
    by_contra hne
    have := hbS_hom α hne
    simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at this
    omega
  have hr_le_m : r ≤ m := by
    have hbot_hom : IsHomogeneousIdeal (⊥ : Ideal (MvPolynomial (Fin h) k)) := by
      intro f hf n; rw [Ideal.mem_bot.mp hf, map_zero]; exact Ideal.zero_mem _
    have hbot_ne : (⊥ : Ideal (MvPolynomial (Fin h) k)) ≠ ⊤ := bot_ne_top
    have hht := homogeneous_ideal_height_sup_span_le (K := k) (h := h)
      (⊥ : Ideal (MvPolynomial (Fin h) k)) hbot_hom hbot_ne
      (Finset.univ.image fun α : Fin m => (bS α : MvPolynomial (Fin h) k))
      (by rintro x hx; obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hx; exact hbS_in_irr α)
    rw [bot_sup_eq, Ideal.height_bot, zero_add, Finset.coe_image, Finset.coe_univ,
      Set.image_univ] at hht
    have hcard : ((Finset.univ.image fun α : Fin m => (bS α : MvPolynomial (Fin h) k)).card : ℕ∞) ≤
        (m : ℕ∞) := by
      exact_mod_cast le_trans Finset.card_image_le (by simp)
    have hrm : (r : ℕ∞) ≤ (m : ℕ∞) :=
      le_trans hF_ht (le_trans (Ideal.height_mono hF_le_bS) (le_trans hht hcard))
    exact Nat.cast_le.mp hrm
  let M : Fin m → Fin N → k := fun α i => bS.repr ⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩ α
  have hM_indep : LinearIndependent k M := by
    rw [Fintype.linearIndependent_iff]
    intro g hg α
    have hall : ∀ x : S, ∑ β : Fin m, g β * bS.repr x β = 0 := by
      intro ⟨x, hx⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨w, rfl⟩ := hx
      have hlin : (⟨∑ i : Fin N, w i • F i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : S) =
          ∑ i : Fin N, w i • (⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩ : S) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul]
      rw [hlin, map_sum]
      have hrepr_sum : ∀ β : Fin m,
          (∑ i : Fin N, bS.repr (w i • ⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩)) β =
          ∑ i : Fin N, w i * M β i := by
        intro β
        rw [show (∑ i : Fin N, bS.repr (w i • ⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩)) β =
            FunLike.evalAddMonoidHom (Fin m →₀ k) β
              (∑ i : Fin N, bS.repr (w i • ⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩)) from rfl,
          map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (bS.repr (w i • ⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩)) β = w i * M β i
        rw [map_smul, smul_apply, smul_eq_mul]
      simp_rw [hrepr_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
      calc
        ∑ β : Fin m, g β * (w i * M β i)
            = w i * ∑ β : Fin m, g β * M β i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
        _ = 0 := by rw [hgi, mul_zero]
    have hα := hall (bS α)
    simp only [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hα
    exact hα
  let linForm : Fin m → MvPolynomial (Fin N) k :=
    fun α => ∑ i : Fin N, MvPolynomial.C (M α i) * MvPolynomial.X i
  have hlin_mem : ∀ α : Fin m, linForm α ∈ p_Z := by
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    have hQ_expand : genericLinearForm p_Z F =
        ∑ α : Fin m, MvPolynomial.C (∑ i : Fin N, genericCoord p_Z i * algebraMap k K (M α i)) *
          MvPolynomial.map (algebraMap k K) (bS α : MvPolynomial (Fin h) k) := by
      unfold genericLinearForm
      have hFi : ∀ i : Fin N, F i = ∑ α : Fin m, MvPolynomial.C (M α i) * (bS α : MvPolynomial (Fin h) k) := by
        intro i
        have h1 := congrArg (Submodule.subtype S) (bS.sum_repr ⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩)
        simpa only [map_sum, map_smul, Submodule.coe_subtype, Algebra.smul_def,
          MvPolynomial.algebraMap_eq] using h1.symm
      calc
        ∑ i : Fin N, MvPolynomial.C (genericCoord p_Z i) * MvPolynomial.map (algebraMap k K) (F i)
            = ∑ i : Fin N, MvPolynomial.C (genericCoord p_Z i) *
                ∑ α : Fin m, MvPolynomial.C (algebraMap k K (M α i)) *
                  MvPolynomial.map (algebraMap k K) (bS α : MvPolynomial (Fin h) k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              conv_lhs => rw [hFi i]
              simp [map_sum, map_mul]
        _ = ∑ α : Fin m, MvPolynomial.C (∑ i : Fin N, genericCoord p_Z i * algebraMap k K (M α i)) *
              MvPolynomial.map (algebraMap k K) (bS α : MvPolynomial (Fin h) k) := by
              simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul]; ring
    rw [hQ_expand] at hQ0
    have hbS_K_indep : LinearIndependent K
        (fun α : Fin m => MvPolynomial.map (algebraMap k K) (bS α : MvPolynomial (Fin h) k)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc α
      by_contra hcα
      let spanC : Submodule k K := Submodule.span k {c α}
      let f0 : spanC →ₗ[k] k :=
        (LinearEquiv.toSpanNonzeroSingleton k K (c α) hcα).symm.toLinearMap
      obtain ⟨π, hπ⟩ := f0.exists_extend
      have hπc : π (c α) = 1 := by
        have hmem : c α ∈ spanC := Submodule.subset_span (Set.mem_singleton _)
        have h1 := LinearMap.congr_fun hπ ⟨c α, hmem⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
        rw [h1]
        have heq : (⟨c α, hmem⟩ : spanC) =
            LinearEquiv.toSpanNonzeroSingleton k K (c α) hcα 1 := by ext; simp
        rw [heq]
        exact LinearEquiv.symm_apply_apply _ 1
      have hlin0 : ∑ β : Fin m, π (c β) • (bS β : MvPolynomial (Fin h) k) = 0 := by
        ext d
        have hd := congrArg (fun p : MvPolynomial (Fin h) K => π (p.coeff d)) hc
        simp only [MvPolynomial.coeff_sum, map_sum] at hd
        have h0_K : π ((0 : MvPolynomial (Fin h) K).coeff d) = 0 := by simp
        rw [h0_K] at hd
        have h0_k : (0 : MvPolynomial (Fin h) k).coeff d = 0 := by simp
        rw [h0_k, MvPolynomial.coeff_sum, ← hd]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
        change π (c β) * (bS β : MvPolynomial (Fin h) k).coeff d =
          π (c β * ((MvPolynomial.map (algebraMap k K) (bS β : MvPolynomial (Fin h) k)).coeff d))
        rw [MvPolynomial.coeff_map, mul_comm (c β), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      have hlinS : ∑ β : Fin m, π (c β) • bS β = 0 := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hlin0
      have hzero := Fintype.linearIndependent_iff.mp bS.linearIndependent (fun β => π (c β)) hlinS α
      rw [hπc] at hzero
      exact one_ne_zero hzero
    intro α
    have hcoeff0 : ∑ i : Fin N, genericCoord p_Z i * algebraMap k K (M α i) = 0 := by
      have := Fintype.linearIndependent_iff.mp hbS_K_indep
        (fun β => ∑ i : Fin N, genericCoord p_Z i * algebraMap k K (M β i))
      apply this
      simpa [Algebra.smul_def] using hQ0
    have hmk0 : algebraMap (MvPolynomial (Fin N) k ⧸ p_Z) K (Ideal.Quotient.mk p_Z (linForm α)) = 0 := by
      simp only [linForm, map_sum, map_mul]
      rw [← hcoeff0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      rfl
    have _ : IsDomain (MvPolynomial (Fin N) k ⧸ p_Z) := Ideal.Quotient.isDomain p_Z
    exact (Ideal.Quotient.eq_zero_iff_mem).mp
      (IsFractionRing.injective (MvPolynomial (Fin N) k ⧸ p_Z) K (by rw [map_zero]; exact hmk0))
  have hm_le_c : (m : ℕ∞) ≤ (c : ℕ∞) := by
    calc
      (m : ℕ∞) = (Ideal.span (Set.range linForm)).height :=
        (height_span_linearIndependent_linearForms M hM_indep).symm
      _ ≤ p_Z.height := Ideal.height_mono (Ideal.span_le.mpr (by rintro _ ⟨α, rfl⟩; exact hlin_mem α))
      _ ≤ (c : ℕ∞) := hpZ_ht
  have hm_le_c' : m ≤ c := Nat.cast_le.mp hm_le_c
  omega

set_option maxHeartbeats 800000 in
/-- **Theorem 15.2 (`sing:codim`)**: High-codimension smoothness of the generic hypersurface
section `Q_y(u) = ∑_i t_i F_i(u)`.

Assume `(d₀ : k) ≠ 0` (`d₀ ≥ 1`, i.e., `p ∤ d₀` in characteristic `p`), `F_0,…,F_{N-1} ∈ k[u_0,…,u_{h-1}]`
are homogeneous of degree `d₀` with `ht(F_0,…,F_{N-1}) ≥ r`, and `p_Z ⊂ k[T_0,…,T_{N-1}]` is a
prime of height `≤ c` with `c < r` (`r - c ≥ 1`). Then:
1. `Q_y := genericLinearForm p_Z F ≠ 0`;
2. `((r - c : ℕ) : ℕ∞) ≤ (jacobianIdeal Q_y).height` in `K[u_0,…,u_{h-1}]` (`K = Frac(k[T]/p_Z)`). -/
theorem sing_codim {k : Type u} [Field k] {N h d₀ r c : ℕ}
    (hd₀ : 1 ≤ d₀) (hd₀_ne : (d₀ : k) ≠ 0)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (hpZ_ht : p_Z.height ≤ (c : ℕ∞))
    (hrc : c < r) :
    genericLinearForm p_Z F ≠ 0 ∧
    ((r - c : ℕ) : ℕ∞) ≤ (jacobianIdeal (genericLinearForm p_Z F)).height := by
  classical
  refine ⟨genericLinearForm_ne_zero hd₀ F hF_hom hF_ht p_Z hpZ_ht hrc, ?_⟩
  let R_Z := MvPolynomial (Fin N) k ⧸ p_Z
  have _ : IsDomain R_Z := Ideal.Quotient.isDomain p_Z
  let K := FractionRing R_Z
  let Q_y : MvPolynomial (Fin h) K := genericLinearForm p_Z F
  let J_Q : Ideal (MvPolynomial (Fin h) K) := jacobianIdeal Q_y
  change ((r - c : ℕ) : ℕ∞) ≤ J_Q.height
  by_cases htop : J_Q = ⊤
  · rw [htop, Ideal.height_top]; exact le_top
  have hQ_hom : Q_y.IsHomogeneous d₀ := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin h) (genericCoord p_Z i)).mul ((hF_hom i).map _)
  have hJQ_hom : IsHomogeneousIdeal J_Q := by
    refine isHomogeneousIdeal_span ?_
    rintro g (rfl | ⟨ℓ, rfl⟩)
    · exact ⟨d₀, hQ_hom⟩
    · exact ⟨d₀ - 1, pderiv_isHomogeneous hQ_hom ℓ⟩
  obtain ⟨q, hq_min, hq_ht⟩ := exists_minimalPrime_height_eq J_Q htop
  have hq_prime : q.IsPrime := hq_min.1.1
  have hJQ_le_q : J_Q ≤ q := hq_min.1.2
  have hq_hom : IsHomogeneousIdeal q := mem_minimalPrimes_isHomogeneous hJQ_hom hq_min
  rw [← hq_ht]
  have hq_le_irr : q ≤ irrelevantIdeal K h := isHomogeneousIdeal_le_irrelevantIdeal hq_hom hq_prime.ne_top
  by_cases hq_eq_irr : q = irrelevantIdeal K h
  · rw [hq_eq_irr, irrelevantIdeal_height]
    have hF_le_irr : Ideal.span (Set.range F) ≤ irrelevantIdeal k h := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_irrelevantIdeal_iff]
      by_contra hne
      have := hF_hom i hne
      simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at this
      omega
    have hr_le_h : (r : ℕ∞) ≤ (h : ℕ∞) :=
      le_trans hF_ht (le_trans (Ideal.height_mono hF_le_irr) (le_of_eq (irrelevantIdeal_height k h)))
    exact le_trans (Nat.cast_le.mpr (Nat.sub_le r c)) hr_le_h
  -- Main transcendence-degree tower argument in `L_q = Frac(K[u]/q)`
  let R_q := MvPolynomial (Fin h) K ⧸ q
  have _ : IsDomain R_q := Ideal.Quotient.isDomain q
  let L_q := FractionRing R_q
  let mk_q : MvPolynomial (Fin h) K →ₐ[K] L_q :=
    (IsScalarTower.toAlgHom K R_q L_q).comp (Ideal.Quotient.mkₐ K q)
  let u : Fin h → L_q := fun i => mk_q (MvPolynomial.X i)
  let t : Fin N → L_q := fun j => algebraMap K L_q (genericCoord p_Z j)
  -- Step A: `trdeg_k L_q = (N - p_Z.height.toNat) + (h - q.height.toNat)`
  have htr_K : Algebra.trdeg k K = ((N - p_Z.height.toNat : ℕ) : Cardinal.{u}) :=
    trdeg_fractionRing_mvPolynomial_quotient k N p_Z
  have htr_Lq_over_K : Algebra.trdeg K L_q = ((h - q.height.toNat : ℕ) : Cardinal.{u}) :=
    trdeg_fractionRing_mvPolynomial_quotient K h q
  have htr_Lq_1 : Algebra.trdeg k L_q =
      ((N - p_Z.height.toNat : ℕ) : Cardinal.{u}) + ((h - q.height.toNat : ℕ) : Cardinal.{u}) := by
    rw [← htr_K, ← htr_Lq_over_K]
    exact (trdeg_add_eq (A := L_q) k K).symm
  -- Step B: Intermediate field `K_u = k(u_0,…,u_{h-1}) ⊆ L_q`
  let K_u : IntermediateField k L_q := IntermediateField.adjoin k (Set.range u)
  let ev_u : MvPolynomial (Fin h) k →ₐ[k] K_u :=
    MvPolynomial.aeval fun i : Fin h => (⟨u i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : K_u)
  have hev_u_val : ∀ f : MvPolynomial (Fin h) k,
      (ev_u f : L_q) = mk_q (MvPolynomial.map (algebraMap k K) f) := by
    intro f
    have hcomp : K_u.val.toRingHom.comp ev_u.toRingHom =
        mk_q.toRingHom.comp (MvPolynomial.map (algebraMap k K)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C]
        rw [show ev_u (MvPolynomial.C c) = algebraMap k K_u c from MvPolynomial.aeval_C _ _]
        change (algebraMap k K_u c : L_q) = mk_q (MvPolynomial.C (algebraMap k K c))
        have h1 : (algebraMap k K_u c : L_q) = algebraMap k L_q c :=
          (IsScalarTower.algebraMap_apply k K_u L_q c).symm
        have h2 : mk_q (MvPolynomial.C (algebraMap k K c)) = algebraMap K L_q (algebraMap k K c) := by
          simp [mk_q]
        rw [h1, h2, ← IsScalarTower.algebraMap_apply k K L_q c]
      · simp [ev_u, u]
    exact RingHom.congr_fun hcomp f
  let p_W : Ideal (MvPolynomial (Fin h) k) := RingHom.ker ev_u.toRingHom
  have hpW_prime : p_W.IsPrime := RingHom.ker_isPrime ev_u.toRingHom
  have hpW_eq_comap : p_W = q.comap (MvPolynomial.map (algebraMap k K)) := by
    ext f
    change ev_u f = 0 ↔ MvPolynomial.map (algebraMap k K) f ∈ q
    rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, hev_u_val]
    constructor
    · intro h0
      have h0' : algebraMap R_q L_q (Ideal.Quotient.mk q (MvPolynomial.map (algebraMap k K) f)) = 0 := h0
      exact (Ideal.Quotient.eq_zero_iff_mem).mp
        (IsFractionRing.injective R_q L_q (by rw [map_zero]; exact h0'))
    · intro hf
      change algebraMap R_q L_q (Ideal.Quotient.mk q (MvPolynomial.map (algebraMap k K) f)) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hf, map_zero]
  have hpW_hom : IsHomogeneousIdeal p_W := by
    intro f hf n
    rw [hpW_eq_comap, Ideal.mem_comap] at hf ⊢
    rw [← homogeneousComponent_map_eq]
    exact hq_hom _ hf n
  have hpW_lt_irr : p_W < irrelevantIdeal k h := by
    have hle : p_W ≤ irrelevantIdeal k h := isHomogeneousIdeal_le_irrelevantIdeal hpW_hom hpW_prime.ne_top
    refine lt_of_le_of_ne hle fun heq => ?_
    apply hq_eq_irr
    refine le_antisymm hq_le_irr ?_
    rw [irrelevantIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : MvPolynomial.X i ∈ p_W := by
      rw [heq]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [hpW_eq_comap, Ideal.mem_comap, MvPolynomial.map_X] at hi
    exact hi
  have hev_u_surj : ∀ z : K_u, ∃ a b : MvPolynomial (Fin h) k, ev_u b ≠ 0 ∧ z = ev_u a / ev_u b := by
    intro z
    let S : Subfield K_u := Subfield.closure (Set.range ev_u)
    have hKu_le : K_u.toSubfield ≤ S.map K_u.val.toRingHom := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨ev_u (MvPolynomial.C a), Subfield.subset_closure ⟨MvPolynomial.C a, rfl⟩,
          by
            change (ev_u (MvPolynomial.C a) : L_q) = algebraMap k L_q a
            simp only [ev_u, MvPolynomial.aeval_C]
            exact (IsScalarTower.algebraMap_apply k K_u L_q a).symm⟩
      · exact ⟨ev_u (MvPolynomial.X i), Subfield.subset_closure ⟨MvPolynomial.X i, rfl⟩,
          by simp [ev_u]⟩
    obtain ⟨z', hz', hval⟩ := hKu_le z.2
    have hzz : z' = z := Subtype.ext hval
    rw [hzz] at hz'
    change z ∈ Subfield.closure (Set.range ev_u) at hz'
    rw [Subfield.mem_closure_iff] at hz'
    obtain ⟨x, hx, y, hy, hxy⟩ := hz'
    have hsub : Subring.closure (Set.range ev_u) = ev_u.toRingHom.range := by
      refine le_antisymm ?_ ?_
      · rw [Subring.closure_le]; rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩
      · rintro _ ⟨f, rfl⟩; exact Subring.subset_closure ⟨f, rfl⟩
    rw [hsub] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    by_cases hb : ev_u b = 0
    · have hxy' : ev_u a / ev_u b = z := hxy
      rw [hb, div_zero] at hxy'
      exact ⟨0, 1, by simp, by rw [← hxy']; simp⟩
    · exact ⟨a, b, hb, hxy.symm⟩
  have htr_Ku : Algebra.trdeg k K_u = ((h - p_W.height.toNat : ℕ) : Cardinal.{u}) :=
    trdeg_eq_sub_ker_height_of_div_surjective ev_u hev_u_surj
  -- Step C: `ev_t : K_u[T_0,…,T_{N-1}] →ₐ[K_u] L_q` sending `X j ↦ t j`
  let ev_t : MvPolynomial (Fin N) K_u →ₐ[K_u] L_q := MvPolynomial.aeval t
  let P_t : Ideal (MvPolynomial (Fin N) K_u) := RingHom.ker ev_t.toRingHom
  have hPt_prime : P_t.IsPrime := RingHom.ker_isPrime ev_t.toRingHom
  have hev_t_surj : ∀ z : L_q, ∃ a b : MvPolynomial (Fin N) K_u, ev_t b ≠ 0 ∧ z = ev_t a / ev_t b := by
    have hK_rep : ∀ w : K, ∃ a b : MvPolynomial (Fin N) K_u,
        ev_t b ≠ 0 ∧ algebraMap K L_q w = ev_t a / ev_t b := by
      intro w
      obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R_Z) w
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmap : ∀ p : MvPolynomial (Fin N) k,
          ev_t (MvPolynomial.map (algebraMap k K_u) p) =
          algebraMap K L_q (algebraMap R_Z K (Ideal.Quotient.mk p_Z p)) := by
        intro p
        have hcomp : ev_t.toRingHom.comp (MvPolynomial.map (algebraMap k K_u)) =
            (algebraMap K L_q).comp ((algebraMap R_Z K).comp (Ideal.Quotient.mk p_Z)) := by
          refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.map_C]
            change ev_t (MvPolynomial.C (algebraMap k K_u c)) =
              algebraMap K L_q (algebraMap R_Z K (Ideal.Quotient.mk p_Z (MvPolynomial.C c)))
            rw [MvPolynomial.aeval_C]
            change algebraMap K_u L_q (algebraMap k K_u c) =
              algebraMap K L_q (algebraMap R_Z K (algebraMap k R_Z c))
            rw [← IsScalarTower.algebraMap_apply k K_u L_q c,
              ← IsScalarTower.algebraMap_apply k R_Z K c,
              ← IsScalarTower.algebraMap_apply k K L_q c]
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.map_X]
            change ev_t (MvPolynomial.X i) = algebraMap K L_q (genericCoord p_Z i)
            simp [ev_t, t]
        exact RingHom.congr_fun hcomp p
      refine ⟨MvPolynomial.map (algebraMap k K_u) f, MvPolynomial.map (algebraMap k K_u) g, ?_, ?_⟩
      · rw [hmap]
        intro h0
        have h1 : algebraMap R_Z K (Ideal.Quotient.mk p_Z g) = 0 :=
          (RingHom.injective (algebraMap K L_q)) (by simpa using h0)
        exact nonZeroDivisors.ne_zero hy (IsFractionRing.injective R_Z K (by simpa using h1))
      · rw [map_div₀, hmap, hmap]
    have hpoly_rep : ∀ f : MvPolynomial (Fin h) K,
        ∃ a b : MvPolynomial (Fin N) K_u, ev_t b ≠ 0 ∧ mk_q f = ev_t a / ev_t b := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C w =>
        obtain ⟨a, b, hb, hw⟩ := hK_rep w
        exact ⟨a, b, hb, by simpa [mk_q] using hw⟩
      | add p₁ p₂ hp₁ hp₂ =>
        obtain ⟨a₁, b₁, hb₁, h1⟩ := hp₁
        obtain ⟨a₂, b₂, hb₂, h2⟩ := hp₂
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_add, h1, h2, map_add, map_mul, map_mul, map_mul]
        field_simp [hb₁, hb₂]
      | mul_X p i hp =>
        obtain ⟨a, b, hb, h1⟩ := hp
        refine ⟨MvPolynomial.C ⟨u i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ * a, b, hb, ?_⟩
        rw [map_mul, h1, map_mul, MvPolynomial.aeval_C]
        change (ev_t a / ev_t b) * u i = (u i * ev_t a) / ev_t b
        ring
    intro z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R_q) z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨af, bf, hbf, hf⟩ := hpoly_rep f
    obtain ⟨ag, bg, hbg, hg⟩ := hpoly_rep g
    have hag_ne : ev_t ag ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hg
      have hg' : algebraMap R_q L_q (Ideal.Quotient.mk q g) = 0 := hg
      exact nonZeroDivisors.ne_zero hy (IsFractionRing.injective R_q L_q (by rw [map_zero]; exact hg'))
    refine ⟨af * bg, bf * ag, by rw [map_mul]; exact mul_ne_zero hbf hag_ne, ?_⟩
    change mk_q f / mk_q g = ev_t (af * bg) / ev_t (bf * ag)
    rw [hf, hg, map_mul, map_mul]
    field_simp [hbf, hbg, hag_ne]
  have htr_Lq_over_Ku : Algebra.trdeg K_u L_q = ((N - P_t.height.toNat : ℕ) : Cardinal.{u}) :=
    trdeg_eq_sub_ker_height_of_div_surjective ev_t hev_t_surj
  have htr_Lq_2 : Algebra.trdeg k L_q =
      ((h - p_W.height.toNat : ℕ) : Cardinal.{u}) + ((N - P_t.height.toNat : ℕ) : Cardinal.{u}) := by
    rw [← htr_Ku, ← htr_Lq_over_Ku]
    exact (trdeg_add_eq (A := L_q) k K_u).symm
  -- Step D: Compare tower expressions: `q.height + p_Z.height = p_W.height + P_t.height`!
  have hht_eq : q.height.toNat + p_Z.height.toNat = p_W.height.toNat + P_t.height.toNat := by
    have heq : ((N - p_Z.height.toNat : ℕ) : Cardinal.{u}) + ((h - q.height.toNat : ℕ) : Cardinal.{u}) =
        ((h - p_W.height.toNat : ℕ) : Cardinal.{u}) + ((N - P_t.height.toNat : ℕ) : Cardinal.{u}) :=
      htr_Lq_1.symm.trans htr_Lq_2
    have h1 := (mvPolynomial_prime_height_le p_Z).1
    have h2 := (mvPolynomial_prime_height_le q).1
    have h3 := (mvPolynomial_prime_height_le p_W).1
    have h4 := (mvPolynomial_prime_height_le P_t).1
    generalize p_Z.height.toNat = nZ at h1 heq
    generalize q.height.toNat = nq at h2 heq
    generalize p_W.height.toNat = nW at h3 heq
    generalize P_t.height.toNat = nT at h4 heq
    have heq_nat : (N - nZ) + (h - nq) = (h - nW) + (N - nT) := by
      have hcast : (((N - nZ + (h - nq) : ℕ) : Cardinal.{u})) = (((h - nW + (N - nT) : ℕ) : Cardinal.{u})) := by
        simpa [Nat.cast_add] using heq
      exact Nat.cast_injective hcast
    omega
  -- Step E: Show `k₀ ≤ P_t.height.toNat`
  let Jcol : Fin h → (Fin N → K_u) :=
    fun ℓ j => ev_u (MvPolynomial.pderiv ℓ (F j))
  let colSpace_Ku : Submodule K_u (Fin N → K_u) := Submodule.span K_u (Set.range Jcol)
  let k₀ := Module.finrank K_u colSpace_Ku
  have hk0_le_Pt : k₀ ≤ P_t.height.toNat := by
    obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent K_u (Set.range Jcol)
    have hs_fin : s.Finite := (Set.finite_range Jcol).subset hs_sub
    let _ : Fintype s := hs_fin.fintype
    have hcard_eq : Fintype.card s = k₀ := by
      have hfr : Module.finrank K_u colSpace_Ku = Fintype.card s := by
        rw [show colSpace_Ku = Submodule.span K_u s from hs_span.symm,
          finrank_span_set_eq_card (s := s) hs_indep]
        exact Set.toFinset_card s
      exact hfr.symm
    let eS : Fin k₀ ≃ s := (Fintype.equivFinOfCardEq hcard_eq).symm
    let v : Fin k₀ → Fin N → K_u := fun α => (eS α).1
    have hv_indep : LinearIndependent K_u v :=
      hs_indep.comp (fun α => eS α) eS.injective
    let linForm : Fin k₀ → MvPolynomial (Fin N) K_u :=
      fun α => ∑ j : Fin N, MvPolynomial.C (v α j) * MvPolynomial.X j
    have hlin_mem : ∀ α : Fin k₀, linForm α ∈ P_t := by
      intro α
      obtain ⟨ℓ, hℓ⟩ := hs_sub (eS α).2
      change ev_t (linForm α) = 0
      simp only [linForm, map_sum, map_mul, MvPolynomial.aeval_C, ev_t, MvPolynomial.aeval_X]
      have hval : ∀ j : Fin N, (v α j : L_q) = mk_q (MvPolynomial.map (algebraMap k K) (MvPolynomial.pderiv ℓ (F j))) := by
        intro j
        have hvj : v α j = Jcol ℓ j := congrFun hℓ.symm j
        rw [hvj]
        exact hev_u_val _
      calc
        ∑ j : Fin N, (v α j : L_q) * t j
            = ∑ j : Fin N, mk_q (MvPolynomial.C (genericCoord p_Z j) *
                MvPolynomial.map (algebraMap k K) (MvPolynomial.pderiv ℓ (F j))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hval j, map_mul, mul_comm]
              rfl
        _ = mk_q (MvPolynomial.pderiv ℓ Q_y) := by
              rw [← map_sum]
              congr 1
              simp only [Q_y, genericLinearForm, map_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
                MvPolynomial.pderiv_map]
        _ = 0 := by
              have hmem : MvPolynomial.pderiv ℓ Q_y ∈ q :=
                hJQ_le_q (Ideal.subset_span (Or.inr ⟨ℓ, rfl⟩))
              change algebraMap R_q L_q (Ideal.Quotient.mk q (MvPolynomial.pderiv ℓ Q_y)) = 0
              rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem, map_zero]
    have hle : (k₀ : ℕ∞) ≤ P_t.height := by
      calc
        (k₀ : ℕ∞) = (Ideal.span (Set.range linForm)).height :=
          (height_span_linearIndependent_linearForms v hv_indep).symm
        _ ≤ P_t.height := Ideal.height_mono (Ideal.span_le.mpr (by rintro _ ⟨α, rfl⟩; exact hlin_mem α))
    rw [← (mvPolynomial_prime_height_le P_t).2] at hle
    exact Nat.cast_le.mp hle
  -- Step F: Connect `k₀` to `jac_strat` via `FractionRing (k[u]/p_W) ≃ₐ[k] K_u`
  let R_W := MvPolynomial (Fin h) k ⧸ p_W
  have _ : IsDomain R_W := Ideal.Quotient.isDomain p_W
  let K_W := FractionRing R_W
  let ιW : R_W →ₐ[k] K_u := Ideal.Quotient.liftₐ p_W ev_u (fun _ ha => ha)
  have hιW_inj : Function.Injective ιW := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
  let eW_hom : K_W →ₐ[k] K_u := IsFractionRing.liftAlgHom (g := ιW) hιW_inj
  have heW_surj : Function.Surjective eW_hom := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := hev_u_surj z
    refine ⟨algebraMap R_W K_W (Ideal.Quotient.mk p_W a) /
      algebraMap R_W K_W (Ideal.Quotient.mk p_W b), ?_⟩
    rw [map_div₀]
    change eW_hom (algebraMap R_W K_W (Ideal.Quotient.mk p_W a)) /
      eW_hom (algebraMap R_W K_W (Ideal.Quotient.mk p_W b)) = ev_u a / ev_u b
    have hliftW : ∀ x : R_W, eW_hom (algebraMap R_W K_W x) = ιW x := fun x =>
      IsLocalization.lift_eq (M := nonZeroDivisors R_W) (g := ιW.toRingHom) _ x
    rw [hliftW, hliftW]
    rfl
  let eW : K_W ≃ₐ[k] K_u := AlgEquiv.ofBijective eW_hom ⟨eW_hom.injective, heW_surj⟩
  have hk0_eq :
      Module.finrank K_W (Submodule.span K_W (Set.range fun ℓ : Fin h => fun i : Fin N =>
        (algebraMap R_W K_W) (Ideal.Quotient.mk p_W (MvPolynomial.pderiv ℓ (F i))))) = k₀ := by
    let S_W : Submodule K_W (Fin N → K_W) :=
      Submodule.span K_W (Set.range fun ℓ : Fin h => fun i : Fin N =>
        (algebraMap R_W K_W) (Ideal.Quotient.mk p_W (MvPolynomial.pderiv ℓ (F i))))
    have hliftW : ∀ x : R_W, eW (algebraMap R_W K_W x) = ιW x := fun x =>
      IsLocalization.lift_eq (M := nonZeroDivisors R_W) (g := ιW.toRingHom) _ x
    have hpush_mem : ∀ v ∈ S_W, (fun i => eW (v i)) ∈ colSpace_Ku := by
      intro v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      have heq : (fun i => eW ((∑ ℓ : Fin h, c ℓ • fun j : Fin N =>
          (algebraMap R_W K_W) (Ideal.Quotient.mk p_W (MvPolynomial.pderiv ℓ (F j)))) i)) =
          ∑ ℓ : Fin h, (eW (c ℓ)) • Jcol ℓ := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hliftW]
        rfl
      rw [heq]
      exact Submodule.sum_mem _ fun ℓ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)
    have hpull_mem : ∀ v ∈ colSpace_Ku, (fun i => eW.symm (v i)) ∈ S_W := by
      intro v hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      have heq : (fun i => eW.symm ((∑ ℓ : Fin h, c ℓ • Jcol ℓ) i)) =
          ∑ ℓ : Fin h, (eW.symm (c ℓ)) • fun j : Fin N =>
            (algebraMap R_W K_W) (Ideal.Quotient.mk p_W (MvPolynomial.pderiv ℓ (F j))) := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        congr 1
        apply eW.injective
        rw [eW.apply_symm_apply, hliftW]; rfl
      rw [heq]
      exact Submodule.sum_mem _ fun ℓ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)
    refine le_antisymm ?_ ?_
    · -- `finrank K_W S_W ≤ k₀`: push a `K_W`-basis of `S_W` forward into `colSpace_Ku`
      let bW := Module.finBasis K_W S_W
      let fW : Fin (Module.finrank K_W S_W) → colSpace_Ku :=
        fun α => ⟨fun i => eW ((bW α : Fin N → K_W) i), hpush_mem _ (bW α).2⟩
      have hfW_indep : LinearIndependent K_u fW := by
        rw [Fintype.linearIndependent_iff]
        intro c hc α
        have hsum0 : ∑ β : Fin (Module.finrank K_W S_W), (eW.symm (c β)) • bW β = 0 := by
          apply Subtype.ext; ext i
          have hi := congrFun (congrArg Subtype.val hc) i
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, fW] at hi ⊢
          apply eW.injective
          rw [map_sum, map_zero]
          simpa [map_mul, eW.apply_symm_apply] using hi
        have h0 := Fintype.linearIndependent_iff.mp bW.linearIndependent (fun β => eW.symm (c β)) hsum0 α
        exact eW.symm.injective (by simpa using h0)
      have hcard := hfW_indep.fintype_card_le_finrank
      simpa using hcard
    · -- `k₀ ≤ finrank K_W S_W`: pull a `K_u`-basis of `colSpace_Ku` back into `S_W`
      let bu := Module.finBasis K_u colSpace_Ku
      let fu : Fin k₀ → S_W :=
        fun α => ⟨fun i => eW.symm ((bu α : Fin N → K_u) i), hpull_mem _ (bu α).2⟩
      have hfu_indep : LinearIndependent K_W fu := by
        rw [Fintype.linearIndependent_iff]
        intro c hc α
        have hsum0 : ∑ β : Fin k₀, (eW (c β)) • bu β = 0 := by
          apply Subtype.ext; ext i
          have hi := congrFun (congrArg Subtype.val hc) i
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, fu] at hi ⊢
          have hku : ∑ x : Fin k₀, eW (c x) * (bu x : Fin N → K_u) i = 0 := by
            apply eW.symm.injective
            rw [map_sum, map_zero]
            simpa [map_mul, eW.symm_apply_apply] using hi
          exact congrArg Subtype.val hku
        have h0 := Fintype.linearIndependent_iff.mp bu.linearIndependent (fun β => eW (c β)) hsum0 α
        exact eW.injective (by simpa using h0)
      have hcard := hfu_indep.fintype_card_le_finrank
      simpa using hcard
  have hjac := jac_strat hd₀ hd₀_ne F hF_hom hF_ht p_W hpW_hom hpW_lt_irr
  dsimp only at hjac
  simp only [RingHom.comp_apply] at hjac
  rw [hk0_eq] at hjac
  have hr_le : r ≤ p_W.height.toNat + k₀ := by
    rw [← (mvPolynomial_prime_height_le p_W).2] at hjac
    exact Nat.cast_le.mp (by simpa using hjac)
  have hpZ_le_c : p_Z.height.toNat ≤ c := by
    rw [← (mvPolynomial_prime_height_le p_Z).2] at hpZ_ht
    exact Nat.cast_le.mp hpZ_ht
  rw [← (mvPolynomial_prime_height_le q).2]
  norm_cast
  omega

/-- **Base-change corollary of Theorem 15.2**: the same codimension lower bound holds after base
change to ANY field extension `L` of `K = Frac(k[T]/p_Z)` (in particular `AlgebraicClosure K`). -/
theorem sing_codim_baseChange {k : Type u} {L : Type*} [Field k] [Field L] {N h d₀ r c : ℕ}
    (hd₀ : 1 ≤ d₀) (hd₀_ne : (d₀ : k) ≠ 0)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (hpZ_ht : p_Z.height ≤ (c : ℕ∞))
    (hrc : c < r)
    (φ : FractionRing (MvPolynomial (Fin N) k ⧸ p_Z) →+* L) :
    MvPolynomial.map φ (genericLinearForm p_Z F) ≠ 0 ∧
    ((r - c : ℕ) : ℕ∞) ≤ (jacobianIdeal (MvPolynomial.map φ (genericLinearForm p_Z F))).height := by
  have ⟨hne, hht⟩ := sing_codim hd₀ hd₀_ne F hF_hom hF_ht p_Z hpZ_ht hrc
  refine ⟨fun h0 => hne (MvPolynomial.map_injective φ φ.injective (by simpa using h0)), ?_⟩
  have hmap_jac : (jacobianIdeal (genericLinearForm p_Z F)).map (MvPolynomial.map φ) =
      jacobianIdeal (MvPolynomial.map φ (genericLinearForm p_Z F)) := by
    unfold jacobianIdeal
    rw [Ideal.map_span]
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨f, rfl | ⟨ℓ, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨ℓ, MvPolynomial.pderiv_map⟩
    · rintro (rfl | ⟨ℓ, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr ⟨ℓ, rfl⟩, MvPolynomial.pderiv_map.symm⟩
  rw [← hmap_jac]
  exact le_trans hht (ideal_height_le_map_fieldHom φ _)

/-- **Subspace form of Theorem 15.2 (`sing:codim`)**: for any `k`-linear subspace `V₀ ⊆ k^h` of
codimension `s = h - e` (`r - c - s ≥ 1`), restricting `F_0,…,F_{N-1}` to `V₀` yields
`Q_y|_{V₀} ≠ 0` and `(jacobianIdeal (Q_y|_{V₀})).height ≥ r - c - s`. -/
theorem sing_codim_subspace {k : Type u} [Field k] {N h e d₀ r c s : ℕ}
    (hd₀ : 1 ≤ d₀) (hd₀_ne : (d₀ : k) ≠ 0)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (hpZ_ht : p_Z.height ≤ (c : ℕ∞))
    (V₀ : Submodule k (Fin h → k))
    (b₀ : Module.Basis (Fin e) k V₀)
    (hs : e + s = h)
    (hrcs : c + s < r) :
    let F_V₀ : Fin N → MvPolynomial (Fin e) k := fun i => restrictFormToSubspace V₀ b₀ (F i)
    genericLinearForm p_Z F_V₀ ≠ 0 ∧
    ((r - c - s : ℕ) : ℕ∞) ≤ (jacobianIdeal (genericLinearForm p_Z F_V₀)).height := by
  intro F_V₀
  have hFV_eq : F_V₀ = fun i => restrictAlgHom V₀ b₀ (F i) := by
    funext i
    simp [F_V₀, restrictFormToSubspace, restrictAlgHom, MvPolynomial.map_id]
  rw [hFV_eq]
  let F_V₀' : Fin N → MvPolynomial (Fin e) k := fun i => restrictAlgHom V₀ b₀ (F i)
  have hFV_hom : ∀ i, (F_V₀' i).IsHomogeneous d₀ :=
    fun i => restrictAlgHom_isHomogeneous V₀ b₀ (hF_hom i)
  have hFV_ht : ((r - s : ℕ) : ℕ∞) ≤ (Ideal.span (Set.range F_V₀')).height := by
    have hmap : (Ideal.span (Set.range F)).map
        (restrictAlgHom V₀ b₀ : MvPolynomial (Fin h) k →+* MvPolynomial (Fin e) k) =
        Ideal.span (Set.range F_V₀') := by
      rw [Ideal.map_span]
      congr 1; ext g; simp [F_V₀']
    have hbound := height_le_map_restrictAlgHom_add_codim hs V₀ b₀ (Ideal.span (Set.range F))
    rw [hmap] at hbound
    have hle : (r : ℕ∞) ≤ (Ideal.span (Set.range F_V₀')).height + (s : ℕ∞) :=
      le_trans hF_ht hbound
    cases hht : (Ideal.span (Set.range F_V₀')).height with
    | top => exact le_top
    | coe m =>
      rw [hht] at hle
      norm_cast at hle ⊢
      omega
  have hres := sing_codim hd₀ hd₀_ne F_V₀' hFV_hom hFV_ht p_Z hpZ_ht (by omega)
  rwa [show r - s - c = r - c - s by omega] at hres

/-- **Characteristic-`p` `universalPolyQ` form of Theorem 15.2**: over any perfect field `k` of
characteristic `p` with `p ∤ d₀`, for a `k`-defined subspace `V₀ ⊆ k^h` of codimension `s`
(`r - c - s ≥ 1`), `universalPolyQ` is nonzero and its Jacobian ideal has height `≥ r - c - s`. -/
theorem sing_codim_universalPolyQ {k : Type u} [Field k] [PerfectField k]
    {p N h e d₀ r c s : ℕ} [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hp_ndvd : ¬ p ∣ d₀)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (hpZ_ht : p_Z.height ≤ (c : ℕ∞))
    (V₀ : Submodule k (Fin h → k))
    (b₀ : Module.Basis (Fin e) k V₀)
    (hs : e + s = h)
    (hrcs : c + s < r) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    let V : Submodule K (Fin h → K) :=
      Submodule.span K (Set.range fun l : Fin e => fun j : Fin h => algebraMap k K ((b₀ l : Fin h → k) j))
    ∃ (b : Module.Basis (Fin e) K V),
      universalPolyQ p N h e p_Z V b F ≠ 0 ∧
      ((r - c - s : ℕ) : ℕ∞) ≤ (jacobianIdeal (universalPolyQ p N h e p_Z V b F)).height ∧
      ((r - c - s : ℕ) : ℕ∞) ≤
        (jacobianIdeal (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
          (universalPolyQ p N h e p_Z V b F))).height := by
  intro K V
  have hd₀_ne : (d₀ : k) ≠ 0 := by
    intro h0; exact hp_ndvd ((CharP.cast_eq_zero_iff k p d₀).mp h0)
  let b₀_K : Fin e → (Fin h → K) := fun l j => algebraMap k K ((b₀ l : Fin h → k) j)
  have hbK_indep : LinearIndependent K b₀_K := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    by_contra hgl
    let spanG : Submodule k K := Submodule.span k {g l}
    let f0 : spanG →ₗ[k] k :=
      (LinearEquiv.toSpanNonzeroSingleton k K (g l) hgl).symm.toLinearMap
    obtain ⟨π, hπ⟩ := f0.exists_extend
    have hπg : π (g l) = 1 := by
      have hmem : g l ∈ spanG := Submodule.subset_span (Set.mem_singleton _)
      have h1 := LinearMap.congr_fun hπ ⟨g l, hmem⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
      rw [h1]
      have heq : (⟨g l, hmem⟩ : spanG) =
          LinearEquiv.toSpanNonzeroSingleton k K (g l) hgl 1 := by ext; simp
      rw [heq]; exact LinearEquiv.symm_apply_apply _ 1
    have h0 : ∑ i : Fin e, π (g i) • b₀ i = 0 := by
      apply Subtype.ext
      ext j
      have hj := congrArg π (congrFun hg j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_zero,
        map_sum] at hj
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      change π (g i) * (b₀ i : Fin h → k) j = π (g i * algebraMap k K ((b₀ i : Fin h → k) j))
      rw [mul_comm (g i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have := Fintype.linearIndependent_iff.mp b₀.linearIndependent (fun i => π (g i)) h0 l
    rw [hπg] at this
    exact one_ne_zero this
  let b : Module.Basis (Fin e) K V := Module.Basis.span hbK_indep
  refine ⟨b, ?_⟩
  let F_V₀ : Fin N → MvPolynomial (Fin e) k := fun i => restrictAlgHom V₀ b₀ (F i)
  let F' : Fin N → MvPolynomial (Fin e) k := fun i => MvPolynomial.map (frobenius k p) (F_V₀ i)
  have hQ_eq : universalPolyQ p N h e p_Z V b F = genericLinearForm p_Z F' := by
    rw [universalPolyQ, genericLinearForm]
    dsimp only
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hres_eq : restrictFormToSubspace V b (F i) =
        MvPolynomial.map (algebraMap k K) (F_V₀ i) := by
      unfold restrictFormToSubspace F_V₀ restrictAlgHom
      have hcomp :
          (MvPolynomial.aeval (R := K)
            (fun j : Fin h => ∑ l : Fin e, MvPolynomial.C ((b l : Fin h → K) j) * MvPolynomial.X l)).toRingHom.comp
            (MvPolynomial.map (algebraMap k K)) =
          (MvPolynomial.map (algebraMap k K)).comp
            (MvPolynomial.aeval (R := k) (fun j : Fin h =>
              ∑ l : Fin e, MvPolynomial.C ((b₀ l : Fin h → k) j) * MvPolynomial.X l)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
        · simp
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.map_X, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.map_C]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hbl : (b l : Fin h → K) = b₀_K l :=
            congrArg Subtype.val (Module.Basis.span_apply hbK_indep l)
          rw [hbl]
      exact RingHom.congr_fun hcomp (F i)
    rw [hres_eq, MvPolynomial.map_map, MvPolynomial.map_map]
    have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    have hfr_comp : (frobenius K p).comp (algebraMap k K) = (algebraMap k K).comp (frobenius k p) := by
      ext c
      change (algebraMap k K c) ^ p = algebraMap k K (c ^ p)
      exact (map_pow (algebraMap k K) c p).symm
    rw [hfr_comp]
  rw [hQ_eq]
  have hF'_hom : ∀ i, (F' i).IsHomogeneous d₀ :=
    fun i => (restrictAlgHom_isHomogeneous V₀ b₀ (hF_hom i)).map (frobenius k p)
  have hF'_ht : ((r - s : ℕ) : ℕ∞) ≤ (Ideal.span (Set.range F')).height := by
    let eFrob : MvPolynomial (Fin e) k ≃+* MvPolynomial (Fin e) k :=
      MvPolynomial.mapEquiv (Fin e) (frobeniusEquiv k p)
    have hmapF : (Ideal.span (Set.range F_V₀)).map (eFrob : MvPolynomial (Fin e) k →+* MvPolynomial (Fin e) k) =
        Ideal.span (Set.range F') := by
      rw [Ideal.map_span]
      congr 1; ext g
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, F', eFrob]
      rfl
    rw [← hmapF, ideal_height_map_ringEquiv eFrob]
    have hmapV : (Ideal.span (Set.range F)).map
        (restrictAlgHom V₀ b₀ : MvPolynomial (Fin h) k →+* MvPolynomial (Fin e) k) =
        Ideal.span (Set.range F_V₀) := by
      rw [Ideal.map_span]; congr 1; ext g; simp [F_V₀]
    have hbound := height_le_map_restrictAlgHom_add_codim hs V₀ b₀ (Ideal.span (Set.range F))
    rw [hmapV] at hbound
    have hle : (r : ℕ∞) ≤ (Ideal.span (Set.range F_V₀)).height + (s : ℕ∞) :=
      le_trans hF_ht hbound
    cases hht : (Ideal.span (Set.range F_V₀)).height with
    | top => exact le_top
    | coe m =>
      rw [hht] at hle
      norm_cast at hle ⊢
      omega
  have hres := sing_codim hd₀ hd₀_ne F' hF'_hom hF'_ht p_Z hpZ_ht (by omega)
  have hbc := sing_codim_baseChange hd₀ hd₀_ne F' hF'_hom hF'_ht p_Z hpZ_ht (by omega)
    (algebraMap K (AlgebraicClosure K))
  rw [show r - s - c = r - c - s by omega] at hres hbc
  exact ⟨hres.1, hres.2, hbc.2⟩

end SingCodim

/-! ## Section 5: Remark 15.3 (`pdiv:sharp`) — Sharpness of `p ∤ d₀` -/

section PDivSharp

/-- **Remark 15.3 (`pdiv:sharp`)**: For any odd prime `p` (`p ≥ 3`), any field `k` of
characteristic `p`, and ANY `r ≥ 2`, the `r` homogeneous degree-`p` forms
`F_i = y_i^p + x_1^{p-1} z_i` in `2r + 1` variables satisfy:
1. Every `F_i` is homogeneous of degree `p`;
2. `(Ideal.span (Set.range F)).height = r`;
3. Yet for `Z = 𝔸^r_k` (`p_Z = ⊥`, `c = 0`), over `L = AlgebraicClosure K` (and already over `K`),
   the singular locus of `{Q_y = 0}` has codimension at most `2` regardless of how large `r` is! -/
theorem pdiv_sharp (k : Type*) [Field k] (p r : ℕ) [Fact p.Prime] [CharP k p]
    (hp3 : 3 ≤ p) (_hr : 2 ≤ r) :
    let F := pdivSharpForms k p r
    let K := FractionRing (MvPolynomial (Fin r) k ⧸ (⊥ : Ideal (MvPolynomial (Fin r) k)))
    let Q_y := genericLinearForm (⊥ : Ideal (MvPolynomial (Fin r) k)) F
    (∀ i, (F i).IsHomogeneous p) ∧
    (Ideal.span (Set.range F)).height = (r : ℕ∞) ∧
    (jacobianIdeal Q_y).height ≤ 2 ∧
    (jacobianIdeal (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) Q_y)).height ≤ 2 := by
  classical
  intro F K Q_y
  have hF_hom : ∀ i : Fin r, (F i).IsHomogeneous p := by
    intro i
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · simpa using (MvPolynomial.isHomogeneous_X k (⟨i.val + 1, by omega⟩ : Fin (2 * r + 1))).pow p
    · have h1 : (MvPolynomial.X (R := k) (0 : Fin (2 * r + 1)) ^ (p - 1)).IsHomogeneous (p - 1) := by
        simpa using (MvPolynomial.isHomogeneous_X k (0 : Fin (2 * r + 1))).pow (p - 1)
      have h2 := MvPolynomial.isHomogeneous_X k (⟨r + 1 + i.val, by omega⟩ : Fin (2 * r + 1))
      have hmul := h1.mul h2
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hmul
  have hF_in_irr : ∀ i : Fin r, F i ∈ irrelevantIdeal k (2 * r + 1) := by
    intro i
    rw [mem_irrelevantIdeal_iff]
    by_contra hne
    have := hF_hom i hne
    simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at this
    omega
  have hF_ht_le : (Ideal.span (Set.range F)).height ≤ (r : ℕ∞) := by
    have hbot_hom : IsHomogeneousIdeal (⊥ : Ideal (MvPolynomial (Fin (2 * r + 1)) k)) := by
      intro f hf n; rw [Ideal.mem_bot.mp hf, map_zero]; exact Ideal.zero_mem _
    have hbot_ne : (⊥ : Ideal (MvPolynomial (Fin (2 * r + 1)) k)) ≠ ⊤ := bot_ne_top
    have hbound := homogeneous_ideal_height_sup_span_le (K := k) (h := 2 * r + 1)
      (⊥ : Ideal (MvPolynomial (Fin (2 * r + 1)) k)) hbot_hom hbot_ne
      (Finset.univ.image F)
      (by rintro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hF_in_irr i)
    rw [bot_sup_eq, Ideal.height_bot, zero_add, Finset.coe_image, Finset.coe_univ,
      Set.image_univ] at hbound
    exact le_trans hbound (by exact_mod_cast le_trans Finset.card_image_le (by simp))
  have hF_ht_ge : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height := by
    let I_x : Ideal (MvPolynomial (Fin (2 * r + 1)) k) :=
      Ideal.span (Set.range F) ⊔ Ideal.span {MvPolynomial.X (0 : Fin (2 * r + 1))}
    have hF_ne_top : Ideal.span (Set.range F) ≠ ⊤ := by
      have hle : Ideal.span (Set.range F) ≤ irrelevantIdeal k (2 * r + 1) :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hF_in_irr i)
      intro htop; rw [htop, top_le_iff] at hle; exact irrelevantIdeal_ne_top (2 * r + 1) hle
    have hF_homI : IsHomogeneousIdeal (Ideal.span (Set.range F)) :=
      isHomogeneousIdeal_span (by rintro _ ⟨i, rfl⟩; exact ⟨p, hF_hom i⟩)
    have hIx_ht_le : I_x.height ≤ (Ideal.span (Set.range F)).height + 1 := by
      have hbound := homogeneous_ideal_height_sup_span_le (K := k) (h := 2 * r + 1)
        (Ideal.span (Set.range F)) hF_homI hF_ne_top
        ({MvPolynomial.X (0 : Fin (2 * r + 1))} : Finset (MvPolynomial (Fin (2 * r + 1)) k))
        (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Ideal.subset_span ⟨0, rfl⟩)
      simpa [I_x] using hbound
    let J_xy : Ideal (MvPolynomial (Fin (2 * r + 1)) k) :=
      Ideal.span (Set.range (fun α : Fin (r + 1) =>
        MvPolynomial.X (Fin.castLE (by omega : r + 1 ≤ 2 * r + 1) α)))
    have hJxy_le_rad : J_xy ≤ I_x.radical := by
      rw [Ideal.span_le]
      rintro _ ⟨α, rfl⟩
      by_cases h0 : α.val = 0
      · have hα0 : Fin.castLE (by omega : r + 1 ≤ 2 * r + 1) α = 0 := by ext; exact h0
        dsimp only
        rw [hα0]
        exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      · let i : Fin r := ⟨α.val - 1, by omega⟩
        have hαi : Fin.castLE (by omega : r + 1 ≤ 2 * r + 1) α = ⟨i.val + 1, by omega⟩ := by
          ext; dsimp [i]; omega
        dsimp only
        rw [hαi]
        refine ⟨p, ?_⟩
        have hFi_in : F i ∈ I_x := Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
        have hX0_in : MvPolynomial.X (R := k) (0 : Fin (2 * r + 1)) ^ (p - 1) *
            MvPolynomial.X ⟨r + 1 + i.val, by omega⟩ ∈ I_x := by
          have hpow : MvPolynomial.X (R := k) (0 : Fin (2 * r + 1)) ^ (p - 1) ∈ I_x := by
            rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]
            exact I_x.mul_mem_left _
              (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
          exact I_x.mul_mem_right _ hpow
        have hsub : MvPolynomial.X (R := k) ⟨i.val + 1, by omega⟩ ^ p =
            F i - MvPolynomial.X (0 : Fin (2 * r + 1)) ^ (p - 1) *
              MvPolynomial.X ⟨r + 1 + i.val, by omega⟩ := by
          simp [F, pdivSharpForms]
        rw [hsub]
        exact I_x.sub_mem hFi_in hX0_in
    have hrad_ht : I_x.radical.height = I_x.height := by
      have hmin : I_x.radical.minimalPrimes = I_x.minimalPrimes := by
        ext P
        simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hP, hrad⟩, hmin⟩
          exact ⟨⟨hP, le_trans Ideal.le_radical hrad⟩, fun Q ⟨hQ, hIQ⟩ hQP =>
            hmin ⟨hQ, hQ.radical_le_iff.mpr hIQ⟩ hQP⟩
        · rintro ⟨⟨hP, hI⟩, hmin⟩
          exact ⟨⟨hP, hP.radical_le_iff.mpr hI⟩, fun Q ⟨hQ, hradQ⟩ hQP =>
            hmin ⟨hQ, le_trans Ideal.le_radical hradQ⟩ hQP⟩
      rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes, hmin]
    have hJxy_ht : J_xy.height = ((r + 1 : ℕ) : ℕ∞) :=
      (coordIdeal_initial_height (L := k) (by omega : r + 1 ≤ 2 * r + 1)).2
    have hle : ((r + 1 : ℕ) : ℕ∞) ≤ (Ideal.span (Set.range F)).height + 1 := by
      calc
        ((r + 1 : ℕ) : ℕ∞) = J_xy.height := hJxy_ht.symm
        _ ≤ I_x.radical.height := Ideal.height_mono hJxy_le_rad
        _ = I_x.height := hrad_ht
        _ ≤ (Ideal.span (Set.range F)).height + 1 := hIx_ht_le
    cases hht : (Ideal.span (Set.range F)).height with
    | top => exact le_top
    | coe m =>
      rw [hht] at hle
      norm_cast at hle ⊢
      omega
  have hF_ht : (Ideal.span (Set.range F)).height = (r : ℕ∞) := le_antisymm hF_ht_le hF_ht_ge
  -- Part 3: Over `L = AlgebraicClosure K`, `jacobianIdeal (map Q_y)` lies in `(X_0, ∑ s_i Y_i)`
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  let Q_L : MvPolynomial (Fin (2 * r + 1)) L := MvPolynomial.map φ Q_y
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have _ : CharP L p := charP_of_injective_algebraMap φ.injective p
  have hex_root : ∀ i : Fin r, ∃ s : L, s ^ p = φ (genericCoord (⊥ : Ideal (MvPolynomial (Fin r) k)) i) := by
    intro i
    let poly : Polynomial L := Polynomial.X ^ p - Polynomial.C (φ (genericCoord (⊥ : Ideal (MvPolynomial (Fin r) k)) i))
    have hdeg : poly.degree ≠ 0 := by
      have hnat : poly.natDegree = p := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow p
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega), hnat]
      exact Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root poly hdeg
    refine ⟨s, ?_⟩
    have : s ^ p - φ (genericCoord (⊥ : Ideal (MvPolynomial (Fin r) k)) i) = 0 := by
      simpa [poly] using hs
    exact sub_eq_zero.mp this
  choose s hs using hex_root
  let linY : MvPolynomial (Fin (2 * r + 1)) L :=
    ∑ i : Fin r, MvPolynomial.C (s i) * MvPolynomial.X ⟨i.val + 1, by omega⟩
  let J2 : Ideal (MvPolynomial (Fin (2 * r + 1)) L) :=
    Ideal.span {MvPolynomial.X (0 : Fin (2 * r + 1)), linY}
  have hQL_eq : Q_L = linY ^ p +
      MvPolynomial.X (0 : Fin (2 * r + 1)) ^ (p - 1) *
        ∑ i : Fin r, MvPolynomial.C (φ (genericCoord (⊥ : Ideal (MvPolynomial (Fin r) k)) i)) *
          MvPolynomial.X ⟨r + 1 + i.val, by omega⟩ := by
    have hlinY_pow : linY ^ p =
        ∑ i : Fin r, MvPolynomial.C (φ (genericCoord (⊥ : Ideal (MvPolynomial (Fin r) k)) i)) *
          MvPolynomial.X ⟨i.val + 1, by omega⟩ ^ p := by
      have hfr := map_sum (frobenius (MvPolynomial (Fin (2 * r + 1)) L) p)
        (fun i : Fin r => MvPolynomial.C (s i) * MvPolynomial.X ⟨i.val + 1, by omega⟩) Finset.univ
      simp only [frobenius_def] at hfr
      rw [show linY ^ p = _ from hfr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← map_pow, hs i]
    rw [hlinY_pow]
    simp only [Q_L, Q_y, genericLinearForm, F, pdivSharpForms, map_sum, map_mul, map_add,
      map_pow, MvPolynomial.map_C, MvPolynomial.map_X, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hJQ_le_J2 : jacobianIdeal Q_L ≤ J2 := by
    rw [jacobianIdeal, Ideal.span_le]
    have hX0_in : MvPolynomial.X (R := L) (0 : Fin (2 * r + 1)) ∈ J2 :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hlinY_in : linY ∈ J2 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rintro g (rfl | ⟨ℓ, rfl⟩)
    · rw [hQL_eq]
      refine J2.add_mem ?_ ?_
      · rw [show p = (p - 1) + 1 by omega, pow_succ]
        exact J2.mul_mem_left _ hlinY_in
      · rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]
        exact J2.mul_mem_right _ (J2.mul_mem_left _ hX0_in)
    · dsimp only
      rw [hQL_eq, map_add]
      have h1 : MvPolynomial.pderiv ℓ (linY ^ p) = 0 := by
        rw [Derivation.leibniz_pow]
        simp
      rw [h1, zero_add, Derivation.leibniz, Derivation.leibniz_pow]
      have hpow1 : MvPolynomial.X (R := L) (0 : Fin (2 * r + 1)) ^ (p - 1) ∈ J2 := by
        rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]
        exact J2.mul_mem_left _ hX0_in
      have hpow2 : MvPolynomial.X (R := L) (0 : Fin (2 * r + 1)) ^ (p - 1 - 1) ∈ J2 := by
        rw [show p - 1 - 1 = (p - 1 - 1 - 1) + 1 by omega, pow_succ]
        exact J2.mul_mem_left _ hX0_in
      refine J2.add_mem ?_ ?_
      · exact J2.mul_mem_right _ hpow1
      · refine J2.mul_mem_left _ ?_
        rw [nsmul_eq_mul]
        exact J2.mul_mem_left _ (J2.mul_mem_right _ hpow2)
  have hJ2_ht_le : J2.height ≤ 2 := by
    have hbot_hom : IsHomogeneousIdeal (⊥ : Ideal (MvPolynomial (Fin (2 * r + 1)) L)) := by
      intro f hf n; rw [Ideal.mem_bot.mp hf, map_zero]; exact Ideal.zero_mem _
    have hbot_ne : (⊥ : Ideal (MvPolynomial (Fin (2 * r + 1)) L)) ≠ ⊤ := bot_ne_top
    have hlinY_irr : linY ∈ irrelevantIdeal L (2 * r + 1) :=
      Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i.val + 1, by omega⟩, rfl⟩)
    have hbound := homogeneous_ideal_height_sup_span_le (K := L) (h := 2 * r + 1)
      (⊥ : Ideal (MvPolynomial (Fin (2 * r + 1)) L)) hbot_hom hbot_ne
      ({MvPolynomial.X (0 : Fin (2 * r + 1)), linY} : Finset (MvPolynomial (Fin (2 * r + 1)) L))
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Ideal.subset_span ⟨0, rfl⟩
        · exact hlinY_irr)
    rw [bot_sup_eq, Ideal.height_bot, zero_add] at hbound
    have hcard : (({MvPolynomial.X (0 : Fin (2 * r + 1)), linY} :
        Finset (MvPolynomial (Fin (2 * r + 1)) L)).card : ℕ∞) ≤ 2 := by
      exact_mod_cast Finset.card_le_two
    simpa [J2] using le_trans hbound hcard
  have hQL_ht : (jacobianIdeal Q_L).height ≤ 2 := le_trans (Ideal.height_mono hJQ_le_J2) hJ2_ht_le
  have hQy_ht : (jacobianIdeal Q_y).height ≤ 2 := by
    have hmap_jac : (jacobianIdeal Q_y).map (MvPolynomial.map φ) = jacobianIdeal Q_L := by
      unfold jacobianIdeal
      rw [Ideal.map_span]
      congr 1; ext g
      simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro ⟨f, rfl | ⟨ℓ, rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ℓ, MvPolynomial.pderiv_map⟩
      · rintro (rfl | ⟨ℓ, rfl⟩)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr ⟨ℓ, rfl⟩, MvPolynomial.pderiv_map.symm⟩
    rw [← hmap_jac] at hQL_ht
    exact le_trans (ideal_height_le_map_fieldHom φ _) hQL_ht
  exact ⟨hF_hom, hF_ht, hQy_ht, hQL_ht⟩

end PDivSharp

/-! ## Section 6: Non-vacuous concrete witness for Theorem 15.2 -/

/-- Non-vacuous concrete witness for Theorem 15.2 (`sing_codim`):
`p = 3`, `k = AlgebraicClosure (ZMod 3)`, `N = h = r = 4`, `c = 0`, `d₀ = 2` (`3 ∤ 2`),
`F_i = X_i^2`, `p_Z = ⊥`. Verifies all hypotheses and concludes `Q_y ≠ 0` and
`(jacobianIdeal Q_y).height ≥ 4`. -/
theorem high_codim_smooth_witness :
    let k := AlgebraicClosure (ZMod 3)
    let F : Fin 4 → MvPolynomial (Fin 4) k := fun i => MvPolynomial.X i ^ 2
    let p_Z : Ideal (MvPolynomial (Fin 4) k) := ⊥
    genericLinearForm p_Z F ≠ 0 ∧
    (4 : ℕ∞) ≤ (jacobianIdeal (genericLinearForm p_Z F)).height := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let k := AlgebraicClosure (ZMod 3)
  let F : Fin 4 → MvPolynomial (Fin 4) k := fun i => MvPolynomial.X i ^ 2
  let p_Z : Ideal (MvPolynomial (Fin 4) k) := ⊥
  have hd₀_ne : ((2 : ℕ) : k) ≠ 0 := by
    intro h0
    have h3 : (3 : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp h0
    omega
  have hF_hom : ∀ i : Fin 4, (F i).IsHomogeneous 2 := fun i => by
    simpa [F] using (MvPolynomial.isHomogeneous_X k i).pow 2
  have hF_ht : (4 : ℕ∞) ≤ (Ideal.span (Set.range F)).height := by
    have hrad : (Ideal.span (Set.range F)).radical = irrelevantIdeal k 4 := by
      refine le_antisymm ?_ ?_
      · have hirr_prime : (irrelevantIdeal k 4).IsPrime :=
          (coordIdeal_initial_height (L := k) (N := 4) (m := 4) le_rfl).1
        rw [hirr_prime.radical_le_iff, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [irrelevantIdeal, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨2, Ideal.subset_span ⟨i, rfl⟩⟩
    have hmin : (Ideal.span (Set.range F)).radical.minimalPrimes =
        (Ideal.span (Set.range F)).minimalPrimes := by
      ext P
      simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hP, hrad⟩, hmin⟩
        exact ⟨⟨hP, le_trans Ideal.le_radical hrad⟩, fun Q ⟨hQ, hIQ⟩ hQP =>
          hmin ⟨hQ, hQ.radical_le_iff.mpr hIQ⟩ hQP⟩
      · rintro ⟨⟨hP, hI⟩, hmin⟩
        exact ⟨⟨hP, hP.radical_le_iff.mpr hI⟩, fun Q ⟨hQ, hradQ⟩ hQP =>
          hmin ⟨hQ, le_trans Ideal.le_radical hradQ⟩ hQP⟩
    have heq : (Ideal.span (Set.range F)).height = (irrelevantIdeal k 4).height := by
      rw [← hrad]
      rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes, hmin]
    rw [heq, irrelevantIdeal_height]
    exact le_rfl
  have hpZ_ht : p_Z.height ≤ (0 : ℕ∞) := by simp [p_Z]
  simpa using sing_codim (k := k) (N := 4) (h := 4) (d₀ := 2) (r := 4) (c := 0)
    (by decide) hd₀_ne F hF_hom hF_ht p_Z hpZ_ht (by decide)

end CarlssonChow
