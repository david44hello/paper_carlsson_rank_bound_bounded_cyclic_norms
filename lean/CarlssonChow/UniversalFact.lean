-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonChow.Defs
public import CarlssonChow.PolyDimension
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open MvPolynomial Ideal

namespace CarlssonChow

/-! # Theorem 9.1 (`univ:fact`): Universal Irreducibility, Schmidt Rank, and Factoriality

This module proves the algebraic parts of Theorem 9.1(a) and Theorem 9.1(b) of the accompanying paper:
1. Flat base change of ideal height under any field homomorphism `φ : k →+* K`.
2. Subspace restriction height bound (`ht(F|_V) + codim(V) ≥ ht(F)`).
3. Core derivation ideal height bound (`ht(H_1|_V, …, H_m|_V) ≥ r - c - s`).
4. Theorem 9.1(a): Schmidt rank (`r - c - s > 2 k_0`), irreducibility of `Q_y|_V`,
   and irreducibility & degree of `P_y|_V` (`r - c - s ≥ 3`).
5. Theorem 9.1(b): Regularity of `A_0 = R_0/(Q_y|_V)` at all primes of height `≤ r - c - s - 2`,
   graded UFD lifting from `A_{0, 𝔪_0}` (Grothendieck's parafactoriality hypothesis),
   complete intersection property for homogeneous height-2 primes containing `Q_y|_V`,
   and non-reducedness (multiplicity `> 1`) along `P_y|_V` in codimension `< r - c - s`.
-/

/-! ## Section 1: Flat base change of ideals and heights under field homomorphisms -/

section FieldBaseChange

/-- A field homomorphism `φ : k →+* K` makes `MvPolynomial (Fin h) K` a free
`MvPolynomial (Fin h) k`-module (with basis given by a `k`-basis of `K`). -/
lemma mvPolynomial_moduleFree_of_ringHom {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (h : ℕ) :
    letI : Algebra k K := φ.toAlgebra
    letI : Algebra (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
      (MvPolynomial.map φ).toAlgebra
    Module.Free (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) := by
  classical
  let : Algebra k K := φ.toAlgebra
  let : Algebra (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    (MvPolynomial.map φ).toAlgebra
  let B := Module.Basis.ofVectorSpace k K
  let ι := Module.Basis.ofVectorSpaceIndex k K
  have hsmul : ∀ (p : MvPolynomial (Fin h) k) (q : MvPolynomial (Fin h) K),
      p • q = MvPolynomial.map φ p * q := fun _ _ => rfl
  let coord : MvPolynomial (Fin h) K → ι → MvPolynomial (Fin h) k := fun f i =>
    ∑ d ∈ f.support, MvPolynomial.monomial d (B.repr (f.coeff d) i)
  have hcoord_coeff : ∀ f i d, (coord f i).coeff d = B.repr (f.coeff d) i := by
    intro f i d
    simp only [coord, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd.symm]
      · intro h; exact absurd hd h
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [hbd.symm]
  let reprFun : MvPolynomial (Fin h) K →ₗ[MvPolynomial (Fin h) k]
      (ι →₀ MvPolynomial (Fin h) k) :=
    { toFun := fun f =>
        Finsupp.onFinset (f.support.biUnion (fun d => (B.repr (f.coeff d)).support))
          (coord f) (fun i hi => by
            by_contra hnot
            apply hi
            ext d
            rw [hcoord_coeff, AddMonoidAlgebra.coeff_zero, zero_apply]
            by_cases hd : d ∈ f.support
            · by_contra hne
              exact hnot (Finset.mem_biUnion.mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩)
            · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_apply])
      map_add' := fun f g => by
        ext i d
        simp only [Finsupp.onFinset_apply, hcoord_coeff,
          AddMonoidAlgebra.coeff_add, add_apply, map_add]
      map_smul' := fun p f => by
        ext i d
        simp only [Finsupp.onFinset_apply, RingHom.id_apply, smul_apply, smul_eq_mul,
          hcoord_coeff, hsmul, MvPolynomial.coeff_mul, map_sum]
        rw [show (∑ x ∈ Finset.antidiagonal d,
            B.repr (((MvPolynomial.map φ) p).coeff x.1 * f.coeff x.2)) i =
            ∑ x ∈ Finset.antidiagonal d,
            (B.repr (((MvPolynomial.map φ) p).coeff x.1 * f.coeff x.2)) i from
          map_sum (FunLike.evalAddMonoidHom (ι →₀ k) i) _ _]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [MvPolynomial.coeff_map]
        change B.repr (algebraMap k K (p.coeff xy.1) * f.coeff xy.2) i = _
        rw [← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul] }
  let toFun : (ι →₀ MvPolynomial (Fin h) k) →ₗ[MvPolynomial (Fin h) k] MvPolynomial (Fin h) K :=
    Finsupp.linearCombination (MvPolynomial (Fin h) k) (fun i => MvPolynomial.C (B i))
  have hleft : ∀ f, toFun (reprFun f) = f := by
    intro f
    ext d
    simp only [toFun, Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum]
    have hterm : ∀ i, ((reprFun f i) • MvPolynomial.C (B i)).coeff d =
        B.repr (f.coeff d) i • B i := by
      intro i
      rw [hsmul, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      change B i * algebraMap k K ((reprFun f i).coeff d) = _
      rw [mul_comm, ← Algebra.smul_def]
      congr 1
      exact hcoord_coeff f i d
    simp_rw [hterm]
    have hsub : (B.repr (f.coeff d)).support ⊆ (reprFun f).support := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro h0
      apply hi
      have := congrArg (fun p : MvPolynomial (Fin h) k => p.coeff d) h0
      simpa [reprFun, hcoord_coeff] using this
    rw [← Finset.sum_subset hsub]
    · simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr (f.coeff d)
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have hright : ∀ g, reprFun (toFun g) = g := by
    intro g
    ext i d
    change (coord (toFun g) i).coeff d = (g i).coeff d
    rw [hcoord_coeff]
    simp only [toFun, Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum, map_sum]
    rw [show (∑ x ∈ g.support, B.repr (((g x) • MvPolynomial.C (B x)).coeff d)) i =
        ∑ x ∈ g.support, B.repr (((g x) • MvPolynomial.C (B x)).coeff d) i from
      map_sum (FunLike.evalAddMonoidHom (ι →₀ k) i) _ _]
    have hterm : ∀ j, B.repr (((g j) • MvPolynomial.C (B j)).coeff d) i =
        if j = i then (g j).coeff d else 0 := by
      intro j
      rw [hsmul, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      change B.repr (B j * algebraMap k K ((g j).coeff d)) i = _
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul,
        B.repr_self, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    simp_rw [hterm]
    by_cases hi : i ∈ g.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd hi h
    · rw [Finsupp.notMem_support_iff.mp hi, AddMonoidAlgebra.coeff_zero, zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  exact Module.Free.of_basis (Module.Basis.ofRepr (LinearEquiv.ofLinearMap reprFun toFun
    (LinearMap.ext hright) (LinearMap.ext hleft)))

/-- Contracting an extended ideal back along `MvPolynomial.map φ` (for any field hom `φ : k →+* K`)
recovers the original ideal. -/
lemma ideal_comap_map_mvPolynomial_of_fieldHom {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) {h : ℕ} (I : Ideal (MvPolynomial (Fin h) k)) :
    (I.map (MvPolynomial.map φ)).comap (MvPolynomial.map φ) = I := by
  classical
  let : Algebra k K := φ.toAlgebra
  refine le_antisymm ?_ Ideal.le_comap_map
  -- Choose a `k`-linear retraction `π : K →ₗ[k] k` with `π 1 = 1`
  have h1ne : (1 : K) ≠ 0 := one_ne_zero
  obtain ⟨π, hπ1⟩ : ∃ π : K →ₗ[k] k, π 1 = 1 := by
    let s : Submodule k K := Submodule.span k {(1 : K)}
    let f0 : s →ₗ[k] k :=
      (LinearEquiv.toSpanNonzeroSingleton k K (1 : K) h1ne).symm.toLinearMap
    obtain ⟨π, hπ⟩ := f0.exists_extend
    refine ⟨π, ?_⟩
    have hmem : (1 : K) ∈ s := Submodule.subset_span (Set.mem_singleton 1)
    have := LinearMap.congr_fun hπ ⟨1, hmem⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at this
    rw [this]
    have h1eq : (⟨1, hmem⟩ : s) = LinearEquiv.toSpanNonzeroSingleton k K (1 : K) h1ne 1 := by
      ext; simp
    rw [h1eq]
    exact LinearEquiv.symm_apply_apply _ 1
  -- Apply `π` coefficientwise to polynomials
  let ret : MvPolynomial (Fin h) K → MvPolynomial (Fin h) k := fun f =>
    ∑ d ∈ f.support, MvPolynomial.monomial d (π (f.coeff d))
  have hret_coeff : ∀ f d, (ret f).coeff d = π (f.coeff d) := by
    intro f d
    simp only [ret, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd.symm]
      · intro h; exact absurd hd h
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [hbd.symm]
  have hret_add : ∀ f g, ret (f + g) = ret f + ret g := fun f g => by
    ext d; simp [hret_coeff, map_add]
  have hret_map : ∀ p : MvPolynomial (Fin h) k, ret (MvPolynomial.map φ p) = p := fun p => by
    ext d
    rw [hret_coeff, MvPolynomial.coeff_map]
    change π (algebraMap k K (p.coeff d)) = p.coeff d
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1, smul_eq_mul, mul_one]
  have hret_mul_map : ∀ (a : MvPolynomial (Fin h) K) (p : MvPolynomial (Fin h) k),
      ret (a * MvPolynomial.map φ p) = ret a * p := fun a p => by
    ext d
    rw [hret_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [hret_coeff, MvPolynomial.coeff_map]
    change π (a.coeff xy.1 * algebraMap k K (p.coeff xy.2)) = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hret_sum : ∀ (s : Finset (MvPolynomial (Fin h) K))
      (g : MvPolynomial (Fin h) K → MvPolynomial (Fin h) K),
      ret (∑ a ∈ s, g a) = ∑ a ∈ s, ret (g a) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext d; simp [hret_coeff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hret_add, ih]
  have hmem : ∀ q ∈ Ideal.span (MvPolynomial.map φ '' (I : Set (MvPolynomial (Fin h) k))),
      ret q ∈ I := by
    intro q hq
    obtain ⟨c, hcsupp, hc⟩ := Submodule.mem_span_set.mp hq
    rw [← hc, Finsupp.sum, hret_sum]
    refine I.sum_mem fun a ha => ?_
    obtain ⟨p, hpI, rfl⟩ := hcsupp ha
    change ret (c (MvPolynomial.map φ p) * MvPolynomial.map φ p) ∈ I
    rw [hret_mul_map]
    exact I.mul_mem_left (ret (c (MvPolynomial.map φ p))) hpI
  intro f hf
  rw [Ideal.mem_comap, Ideal.map] at hf
  have hrf := hmem _ hf
  rwa [hret_map] at hrf

/-- Any field homomorphism `φ : k →+* K` preserves (never decreases) ideal height in
`MvPolynomial (Fin h)`. -/
lemma ideal_height_le_map_fieldHom {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) {h : ℕ} (I : Ideal (MvPolynomial (Fin h) k)) :
    I.height ≤ (I.map (MvPolynomial.map φ)).height := by
  classical
  let : Algebra k K := φ.toAlgebra
  let : Algebra (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    (MvPolynomial.map φ).toAlgebra
  have : Module.Free (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    mvPolynomial_moduleFree_of_ringHom φ h
  have : Module.Flat (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    Module.Flat.of_free
  have : Algebra.HasGoingDown (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    Algebra.HasGoingDown.of_flat
  by_cases htop : I.map (MvPolynomial.map φ) = ⊤
  · rw [htop, Ideal.height_top]; exact le_top
  obtain ⟨q, hq_min, hq_ht⟩ := exists_minimalPrime_height_eq (I.map (MvPolynomial.map φ)) htop
  have : q.IsPrime := hq_min.1.1
  let p := q.comap (MvPolynomial.map φ)
  have : p.IsPrime := Ideal.IsPrime.comap (MvPolynomial.map φ)
  have hIp : I ≤ p := Ideal.le_comap_of_map_le hq_min.1.2
  have hp_le_q : p.height ≤ q.height :=
    height_under_le_of_hasGoingDown (R := MvPolynomial (Fin h) k)
      (S := MvPolynomial (Fin h) K) q
  calc
    I.height ≤ p.height := Ideal.height_mono hIp
    _ ≤ q.height := hp_le_q
    _ = (I.map (MvPolynomial.map φ)).height := hq_ht

lemma ideal_map_fieldHom_ne_top {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) {h : ℕ} {I : Ideal (MvPolynomial (Fin h) k)} (hI : I ≠ ⊤) :
    I.map (MvPolynomial.map φ) ≠ ⊤ := by
  intro htop
  apply hI
  rw [← ideal_comap_map_mvPolynomial_of_fieldHom φ I, htop, Ideal.comap_top]

end FieldBaseChange

/-! ## Section 2: Subspace restriction preserves homogeneity and drops height by at most `codim V` -/

section SubspaceRestriction

/-- The `K`-algebra homomorphism restricting `K[u_1,…,u_h]` to `V ⊆ K^h` in coordinates `b`. -/
def restrictAlgHom {K : Type*} [Field K] {h e : ℕ}
    (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V) :
    MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin e) K :=
  MvPolynomial.aeval
    (fun j : Fin h => ∑ l : Fin e, MvPolynomial.C ((b l : Fin h → K) j) * MvPolynomial.X l)

lemma restrictFormToSubspace_eq {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {h e : ℕ} (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    (f : MvPolynomial (Fin h) k) :
    restrictFormToSubspace V b f = restrictAlgHom V b (MvPolynomial.map (algebraMap k K) f) :=
  rfl

lemma restrictAlgHom_isHomogeneous {K : Type*} [Field K] {h e : ℕ}
    (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    {f : MvPolynomial (Fin h) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (restrictAlgHom V b f).IsHomogeneous d := by
  have hlin : ∀ j : Fin h,
      (∑ l : Fin e, MvPolynomial.C ((b l : Fin h → K) j) * MvPolynomial.X l).IsHomogeneous 1 := by
    intro j
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin e) ((b l : Fin h → K) j)).mul
      (MvPolynomial.isHomogeneous_X K l)
  -- Express `f` as a sum of monomials of degree `d`
  rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hm_deg : ∑ j ∈ m.support, m j = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    Finsupp.prod, map_prod]
  have hprod : (∏ j ∈ m.support,
      (restrictAlgHom V b (MvPolynomial.X j)) ^ (m j)).IsHomogeneous (∑ j ∈ m.support, m j) := by
    induction m.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin e) K
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha1 : ((restrictAlgHom V b (MvPolynomial.X a)) ^ (m a)).IsHomogeneous (m a) := by
        simpa [restrictAlgHom] using (hlin a).pow (m a)
      exact ha1.mul ih
  rw [hm_deg] at hprod
  have hC : (algebraMap K (MvPolynomial (Fin e) K) (f.coeff m)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin e) (f.coeff m)
  simpa using hC.mul hprod

lemma restrictFormToSubspace_isHomogeneous {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {h e : ℕ} (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    {f : MvPolynomial (Fin h) k} {d : ℕ} (hf : f.IsHomogeneous d) :
    (restrictFormToSubspace V b f).IsHomogeneous d :=
  restrictAlgHom_isHomogeneous V b (hf.map (algebraMap k K))

/-- Linear change of variables on `MvPolynomial (Fin h) K` from an invertible matrix. -/
private def linearChangeEquiv {K : Type*} [Field K] {h : ℕ}
    (M : Matrix (Fin h) (Fin h) K) (hM : IsUnit M.det) :
    MvPolynomial (Fin h) K ≃ₐ[K] MvPolynomial (Fin h) K := by
  let M_inv : Matrix (Fin h) (Fin h) K := M⁻¹
  have hM_mul : M * M_inv = 1 := Matrix.mul_nonsing_inv M hM
  have hM_inv_mul : M_inv * M = 1 := Matrix.nonsing_inv_mul M hM
  let φ : MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin h) K :=
    MvPolynomial.aeval (fun j => ∑ l : Fin h, MvPolynomial.C (M j l) * MvPolynomial.X l)
  let ψ : MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin h) K :=
    MvPolynomial.aeval (fun j => ∑ l : Fin h, MvPolynomial.C (M_inv j l) * MvPolynomial.X l)
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · refine MvPolynomial.algHom_ext fun j => ?_
    change φ (ψ (MvPolynomial.X j)) = MvPolynomial.X j
    simp only [φ, ψ, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ t : Fin h,
        ∑ l : Fin h, MvPolynomial.C (M_inv j l) * (MvPolynomial.C (M l t) * MvPolynomial.X t) =
          MvPolynomial.C ((M_inv * M) j t) * MvPolynomial.X t := by
      intro t
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rfl
    simp_rw [hsum, hM_inv_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ htj; simp [htj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · refine MvPolynomial.algHom_ext fun j => ?_
    change ψ (φ (MvPolynomial.X j)) = MvPolynomial.X j
    simp only [φ, ψ, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ t : Fin h,
        ∑ l : Fin h, MvPolynomial.C (M j l) * (MvPolynomial.C (M_inv l t) * MvPolynomial.X t) =
          MvPolynomial.C ((M * M_inv) j t) * MvPolynomial.X t := by
      intro t
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rfl
    simp_rw [hsum, hM_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ htj; simp [htj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma ideal_height_le_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (J : Ideal A) :
    J.height ≤ (J.map (f : A →+* B)).height := by
  by_cases htop : J.map (f : A →+* B) = ⊤
  · rw [htop, Ideal.height_top]; exact le_top
  obtain ⟨q, hq_min, hq_ht⟩ := exists_minimalPrime_height_eq (J.map (f : A →+* B)) htop
  have : q.IsPrime := hq_min.1.1
  let p := q.comap (f : A →+* B)
  have : p.IsPrime := Ideal.IsPrime.comap (f : A →+* B)
  have hJp : J ≤ p := Ideal.le_comap_of_map_le hq_min.1.2
  rw [← hq_ht]
  refine (Ideal.height_mono hJp).trans ?_
  rw [PrimeSpectrum.height_eq_orderHeight ⟨p, inferInstance⟩,
    PrimeSpectrum.height_eq_orderHeight ⟨q, inferInstance⟩,
    Order.height_eq_iSup_last_eq, Order.height_eq_iSup_last_eq]
  refine iSup_le fun s => iSup_le fun hs => ?_
  let s' : LTSeries (PrimeSpectrum B) :=
    { length := s.length
      toFun := fun i => ⟨(s i).asIdeal.map (f : A →+* B),
        Ideal.map_isPrime_of_equiv f⟩
      step := fun i => by
        have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
        change (s i.castSucc).asIdeal.map (f : A →+* B) < (s i.succ).asIdeal.map (f : A →+* B)
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
        have h1 := congrArg (Ideal.comap (f : A →+* B)) heq
        rwa [Ideal.comap_map_of_bijective _ f.bijective,
          Ideal.comap_map_of_bijective _ f.bijective] at h1 }
  have hs'_last : s'.last = ⟨q, inferInstance⟩ := by
    ext x
    change x ∈ (s.last).asIdeal.map (f : A →+* B) ↔ x ∈ q
    rw [hs]
    change x ∈ p.map (f : A →+* B) ↔ x ∈ q
    rw [Ideal.map_comap_of_surjective _ f.surjective]
  exact le_iSup_of_le s' (le_iSup_of_le hs'_last le_rfl)

/-- A ring equivalence preserves ideal height. -/
lemma ideal_height_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).height = I.height := by
  refine le_antisymm ?_ (ideal_height_le_map_ringEquiv e I)
  have hback : (I.map (e : R →+* S)).map (e.symm : S →+* R) = I := by
    rw [Ideal.map_map]
    have : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R := by ext x; simp
    rw [this, Ideal.map_id]
  have h2 := ideal_height_le_map_ringEquiv e.symm (I.map (e : R →+* S))
  rwa [hback] at h2

/-- Restricting a homogeneous ideal of `K[u_1,…,u_h]` to a `K`-linear subspace `V ⊆ K^h` of
dimension `e` (codimension `s = h - e`) drops height by at most `s`. -/
theorem height_le_map_restrictAlgHom_add_codim {K : Type*} [Field K] {h e s : ℕ}
    (hes : e + s = h)
    (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    (I : Ideal (MvPolynomial (Fin h) K)) :
    I.height ≤ (I.map (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K)).height + s := by
  classical
  -- Extend `b` to a basis of `Fin h → K`
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  have hW_dim : Module.finrank K W = s := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    have hV_dim : Module.finrank K V = e := by simpa using Module.finrank_eq_card_basis b
    have htop_dim : Module.finrank K (Fin h → K) = h := Module.finrank_fin_fun K
    omega
  let bW : Module.Basis (Fin s) K W :=
    (Module.finBasis K W).reindex (finCongr hW_dim)
  let eqFin : Fin e ⊕ Fin s ≃ Fin h := finSumFinEquiv.trans (finCongr hes)
  let bSum : Module.Basis (Fin e ⊕ Fin s) K (Fin h → K) :=
    (b.prod bW).map (Submodule.prodEquivOfIsCompl V W hW)
  let B : Module.Basis (Fin h) K (Fin h → K) := bSum.reindex eqFin
  have hB_left : ∀ l : Fin e, B (eqFin (Sum.inl l)) = (b l : Fin h → K) := by
    intro l
    simp only [B, bSum, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Function.comp_apply,
      Sum.elim_inl]
    change (V.subtype.coprod W.subtype) (b l, 0) = (b l : Fin h → K)
    simp
  -- Define invertible matrix `M j k = (B k) j`
  let M : Matrix (Fin h) (Fin h) K := Matrix.of fun j k => B k j
  have hM_unit : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have hM_eq : M = (Pi.basisFun K (Fin h)).toMatrix B := by
      ext j k
      simp [M, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hM_eq]
    exact isUnit_iff_exists_inv.mpr ⟨B.toMatrix (Pi.basisFun K (Fin h)),
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin h)) B⟩
  let ψ := linearChangeEquiv M hM_unit
  -- Coordinate projection `proj : K[X_0,…,X_{h-1}] →ₐ[K] K[ξ_0,…,ξ_{e-1}]`
  let proj : MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin e) K :=
    MvPolynomial.aeval (fun k : Fin h =>
      match eqFin.symm k with
      | Sum.inl l => MvPolynomial.X l
      | Sum.inr _ => 0)
  have hcomp : proj.comp ψ.toAlgHom = restrictAlgHom V b := by
    refine MvPolynomial.algHom_ext fun j => ?_
    change proj (ψ (MvPolynomial.X j)) = restrictAlgHom V b (MvPolynomial.X j)
    have hψX : ψ (MvPolynomial.X j) = ∑ l : Fin h, MvPolynomial.C (M j l) * MvPolynomial.X l := by
      simp [ψ, linearChangeEquiv]
    rw [hψX, map_sum]
    simp only [map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, restrictAlgHom,
      MvPolynomial.aeval_X]
    rw [← eqFin.sum_comp]
    rw [Fintype.sum_sum_type]
    have hright_zero : ∑ r : Fin s,
        algebraMap K (MvPolynomial (Fin e) K) (M j (eqFin (Sum.inr r))) *
          proj (MvPolynomial.X (eqFin (Sum.inr r))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [proj]
    rw [hright_zero, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [proj, MvPolynomial.aeval_X, Equiv.symm_apply_apply, M, Matrix.of_apply,
      hB_left l]
  -- `proj` is surjective with kernel spanned by the `s` variables `X (eqFin (Sum.inr r))`
  have hproj_surj : Function.Surjective proj := by
    intro g
    let incl : MvPolynomial (Fin e) K →ₐ[K] MvPolynomial (Fin h) K :=
      MvPolynomial.aeval (fun l : Fin e => MvPolynomial.X (eqFin (Sum.inl l)))
    refine ⟨incl g, ?_⟩
    have hid : proj.comp incl = AlgHom.id K (MvPolynomial (Fin e) K) := by
      refine MvPolynomial.algHom_ext fun l => ?_
      simp [proj, incl]
    exact AlgHom.congr_fun hid g
  let S_L : Finset (MvPolynomial (Fin h) K) :=
    Finset.univ.image (fun r : Fin s => MvPolynomial.X (eqFin (Sum.inr r)))
  have hSL_card : S_L.card ≤ s := Finset.card_image_le.trans (by simp)
  have hker : RingHom.ker (proj : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) =
      Ideal.span (S_L : Set (MvPolynomial (Fin h) K)) := by
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker] at hf
      let incl : MvPolynomial (Fin e) K →ₐ[K] MvPolynomial (Fin h) K :=
        MvPolynomial.aeval (fun l : Fin e => MvPolynomial.X (eqFin (Sum.inl l)))
      have hsub : f - incl (proj f) ∈ Ideal.span (S_L : Set (MvPolynomial (Fin h) K)) := by
        clear hf
        induction f using MvPolynomial.induction_on with
        | C c => simp [proj, incl]
        | add p q hp hq =>
          have : p + q - incl (proj (p + q)) = (p - incl (proj p)) + (q - incl (proj q)) := by
            simp only [map_add]; ring
          rw [this]
          exact Ideal.add_mem _ hp hq
        | mul_X p k hp =>
          have : p * MvPolynomial.X k - incl (proj (p * MvPolynomial.X k)) =
              (p - incl (proj p)) * MvPolynomial.X k +
              incl (proj p) * (MvPolynomial.X k - incl (proj (MvPolynomial.X k))) := by
            simp only [map_mul]; ring
          rw [this]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
          cases hk : eqFin.symm k with
          | inl l =>
            have hkeq : k = eqFin (Sum.inl l) := by rw [← hk, Equiv.apply_symm_apply]
            simp [proj, incl, hkeq]
          | inr r =>
            have hkeq : k = eqFin (Sum.inr r) := by rw [← hk, Equiv.apply_symm_apply]
            have hproj0 : proj (MvPolynomial.X k) = 0 := by simp [proj, hk]
            rw [hproj0, map_zero, sub_zero, hkeq]
            exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
      have hpf : proj f = 0 := hf
      rw [hpf, map_zero, sub_zero] at hsub
      exact hsub
    · rw [Ideal.span_le]
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem
      change proj (MvPolynomial.X (eqFin (Sum.inr r))) = 0
      simp [proj]
  -- Now chain height preservation under `ψ` and `ideal_height_le_map_quotient_add_card`
  let J := I.map (ψ.toRingEquiv : MvPolynomial (Fin h) K →+* MvPolynomial (Fin h) K)
  have hI_eq_J : I.height = J.height := (ideal_height_map_ringEquiv ψ.toRingEquiv I).symm
  let projR : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K := proj.toRingHom
  let qEquiv : (MvPolynomial (Fin h) K ⧸ RingHom.ker projR) ≃+* MvPolynomial (Fin e) K :=
    RingHom.quotientKerEquivOfSurjective (f := projR) hproj_surj
  let eKer : (MvPolynomial (Fin h) K ⧸ Ideal.span (S_L : Set (MvPolynomial (Fin h) K))) ≃+* MvPolynomial (Fin e) K :=
    (Ideal.quotEquivOfEq hker.symm).trans qEquiv
  have hcomp_ring : (eKer : (MvPolynomial (Fin h) K ⧸ Ideal.span (S_L : Set (MvPolynomial (Fin h) K))) →+* MvPolynomial (Fin e) K).comp
      (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K)))) = projR := by
    refine RingHom.ext fun f => ?_
    change qEquiv ((Ideal.quotEquivOfEq hker.symm) (Ideal.Quotient.mk _ f)) = projR f
    rw [Ideal.quotEquivOfEq_mk]
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hproj_surj f
  have hcomp_total : projR.comp (ψ.toRingEquiv : MvPolynomial (Fin h) K →+* MvPolynomial (Fin h) K) =
      (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) :=
    RingHom.ext fun f => AlgHom.congr_fun hcomp f
  have hmap2 : (J.map (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K))))).map (eKer : _ →+* _) =
      I.map (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) := by
    rw [Ideal.map_map, hcomp_ring, Ideal.map_map, hcomp_total]
  have hmap_eq : (J.map (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K))))).height =
      (I.map (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K)).height := by
    rw [← hmap2]
    exact (ideal_height_map_ringEquiv eKer _).symm
  by_cases hJtop : J ⊔ Ideal.span (S_L : Set (MvPolynomial (Fin h) K)) = ⊤
  · have hqtop : J.map (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K)))) = ⊤ := by
      rw [Ideal.eq_top_iff_one] at hJtop ⊢
      obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp hJtop
      have h1 : Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K))) a = 1 := by
        have hsum := congrArg (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K)))) hab
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb', add_zero, map_one] at hsum
        exact hsum
      rw [← h1]
      exact Ideal.mem_map_of_mem _ ha
    rw [← hmap_eq, hqtop, Ideal.height_top]
    exact le_top
  · have hJ_le := ideal_height_le_map_quotient_add_card (K := K) J S_L hJtop
    rw [hI_eq_J, ← hmap_eq]
    exact hJ_le.trans (by gcongr)

end SubspaceRestriction

/-! ## Section 3: Core derivation ideal height bound (`ht(H_1|_V, …, H_m|_V) ≥ r - c - s`) -/

section CoreHeightBound

lemma homogeneousComponent_mul_antidiag {K : Type*} [CommSemiring K] {h : ℕ}
    (n : ℕ) (a b : MvPolynomial (Fin h) K) :
    MvPolynomial.homogeneousComponent n (a * b) =
      ∑ k ∈ Finset.antidiagonal n,
        MvPolynomial.homogeneousComponent k.1 a * MvPolynomial.homogeneousComponent k.2 b := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  split_ifs with hd
  · rw [MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_sum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    let d1 : ℕ := p.1.degree
    let d2 : ℕ := p.2.degree
    have hd12 : d1 + d2 = n := by
      have : d.degree = d1 + d2 := by rw [← hp_sum, map_add]
      rw [← this]; exact hd
    rw [Finset.sum_eq_single (d1, d2)]
    · simp [d1, d2]
    · intro k _ hk
      by_cases h1 : d1 = k.1
      · by_cases h2 : d2 = k.2
        · exfalso; exact hk (Prod.ext h1.symm h2.symm)
        · simp [d2, h2]
      · simp [d1, h1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hd12) hnot
  · symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_sum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      have hp_sum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
      have htot : d.degree = p.1.degree + p.2.degree := by rw [← hp_sum, map_add]
      exact hd (by omega)
    · simp
    · simp
    · simp

lemma homogeneousComponent_of_isHomogeneous {K : Type*} [CommSemiring K] {h d n : ℕ}
    {f : MvPolynomial (Fin h) K} (hf : f.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent n f = if n = d then f else 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  have hw : Finsupp.weight 1 m = m.degree := by
    change (∑ x ∈ m.support, m x * 1) = ∑ i ∈ m.support, m i
    simp
  split_ifs with h1 h2 h2
  · rfl
  · simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_contra hne
    have hm := hf hne
    rw [hw] at hm
    exact h2 (h1.symm.trans hm)
  · subst h2
    by_contra hne
    have hm := hf (Ne.symm hne)
    rw [hw] at hm
    exact h1 hm
  · simp

/-- An ideal generated by homogeneous polynomials is homogeneous. -/
lemma isHomogeneousIdeal_span {K : Type*} [CommRing K] {h : ℕ}
    {S : Set (MvPolynomial (Fin h) K)} (hS : ∀ f ∈ S, ∃ d, f.IsHomogeneous d) :
    IsHomogeneousIdeal (Ideal.span S) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro n
    obtain ⟨d, hd⟩ := hS x hx
    rw [homogeneousComponent_of_isHomogeneous hd]
    split_ifs
    · exact Ideal.subset_span hx
    · exact Ideal.zero_mem _
  | zero => intro n; simp
  | add x y _ _ hx hy =>
    intro n
    rw [map_add]
    exact Ideal.add_mem _ (hx n) (hy n)
  | smul a x _ hx =>
    intro n
    change MvPolynomial.homogeneousComponent n (a * x) ∈ Ideal.span S
    rw [homogeneousComponent_mul_antidiag]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hx k.2)

lemma mvPolynomial_map_frobenius_universalPolyP {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    MvPolynomial.map (frobenius K p) (universalPolyP p N h e p_Z V b F) =
      (universalPolyQ p N h e p_Z V b F) ^ p := by
  intro K
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (MvPolynomial (Fin e) K) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin e) K) p
  unfold universalPolyP universalPolyQ
  rw [map_sum, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, MvPolynomial.map_C, mul_pow, ← MvPolynomial.C_pow, frobenius_def]

lemma universalPolyQ_isHomogeneous {k : Type*} [Field k] (p N h e d₀ : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀) :
    (universalPolyQ p N h e p_Z V b F).IsHomogeneous d₀ := by
  let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  unfold universalPolyQ
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 : (MvPolynomial.map (frobenius K p) (restrictFormToSubspace V b (F i))).IsHomogeneous d₀ :=
    (restrictFormToSubspace_isHomogeneous V b (hF_hom i)).map (frobenius K p)
  simpa using (MvPolynomial.isHomogeneous_C (Fin e) (genericCoord p_Z i)).mul h1

lemma universalPolyP_isHomogeneous {k : Type*} [Field k] (p N h e d₀ : ℕ)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀) :
    (universalPolyP p N h e p_Z V b F).IsHomogeneous (p * d₀) := by
  unfold universalPolyP
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 : ((restrictFormToSubspace V b (F i)) ^ p).IsHomogeneous (p * d₀) := by
    rw [mul_comm]
    exact (restrictFormToSubspace_isHomogeneous V b (hF_hom i)).pow p
  simpa using (MvPolynomial.isHomogeneous_C (Fin e) (genericCoord p_Z i)).mul h1

lemma mvPolynomialCoeffDerivation_universalPolyQ {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (D : Derivation k (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    mvPolynomialCoeffDerivation D (universalPolyQ p N h e p_Z V b F) =
      ∑ i : Fin N, MvPolynomial.C (D (genericCoord p_Z i)) *
        MvPolynomial.map (frobenius K p) (restrictFormToSubspace V b (F i)) := by
  intro K
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  unfold universalPolyQ
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, mvPolynomialCoeffDerivation_C,
    mvPolynomialCoeffDerivation_map_frobenius p D, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- **Core height lower bound for Theorem 9.1:**
There exist `m = N - c` derivations `D : Fin m → Derivation k K K` whose images
`H j = D_j(Q_y|_V)` are homogeneous of degree `d_0` and generate an ideal of height at least
`r - c - s` in `R_0 = K[ξ_1,…,ξ_e]`. -/
theorem exists_derivations_universalPolyQ_height {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    let m : ℕ := N - p_Z.height.toNat
    ∃ D : Fin m → Derivation k K K,
      ((r - p_Z.height.toNat - s : ℕ) : ℕ∞) ≤
        (Ideal.span (Set.range (fun j : Fin m =>
          mvPolynomialCoeffDerivation (D j) (universalPolyQ p N h e p_Z V b F)))).height := by
  classical
  intro K m
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨D, hD_ind⟩ := exists_derivations_full_rank_of_prime k N p_Z
  refine ⟨D, ?_⟩
  let H : Fin m → MvPolynomial (Fin e) K := fun j =>
    mvPolynomialCoeffDerivation (D j) (universalPolyQ p N h e p_Z V b F)
  let F_tilde : Fin N → MvPolynomial (Fin e) K := fun i => restrictFormToSubspace V b (F i)
  let F_frob : Fin N → MvPolynomial (Fin e) K := fun i => MvPolynomial.map (frobenius K p) (F_tilde i)
  have hH_eq : ∀ j : Fin m, H j = ∑ i : Fin N, MvPolynomial.C (D j (genericCoord p_Z i)) * F_frob i :=
    fun j => mvPolynomialCoeffDerivation_universalPolyQ p N h e p_Z V b F (D j)
  have hFfrob_hom : ∀ i, (F_frob i).IsHomogeneous d₀ := fun i =>
    (restrictFormToSubspace_isHomogeneous V b (hF_hom i)).map (frobenius K p)
  -- `c := p_Z.height.toNat ≤ N`
  have hc_le : p_Z.height.toNat ≤ N := by
    have hlt : p_Z.height ≤ (N : ℕ∞) := by
      have h1 := Ideal.height_le_ringKrullDim_of_ne_top (I := p_Z) (Ideal.IsPrime.ne_top inferInstance)
      rw [mvPolynomial_ringKrullDim k N] at h1
      exact WithBot.coe_le_coe.mp (by simpa using h1)
    exact ENat.toNat_le_of_le_natCast hlt
  let c : ℕ := p_Z.height.toNat
  have hmc : m + c = N := Nat.sub_add_cancel hc_le
  -- Extend the `m` linearly independent Jacobian rows `J_rows` to a spanning set by adding `c` rows `W`
  let J_rows : Fin m → (Fin N → K) := fun j i => D j (genericCoord p_Z i)
  let S_J : Submodule K (Fin N → K) := Submodule.span K (Set.range J_rows)
  obtain ⟨S_W, hSW⟩ := Submodule.exists_isCompl S_J
  have hSW_dim : Module.finrank K S_W = c := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hSW
    have hD_ind' : LinearIndependent K J_rows := hD_ind
    have hJ_dim : Module.finrank K S_J = m := by
      simpa [S_J] using finrank_span_eq_card hD_ind'
    have hN_dim : Module.finrank K (Fin N → K) = N := Module.finrank_fin_fun K
    omega
  let bW : Module.Basis (Fin c) K S_W := (Module.finBasis K S_W).reindex (finCongr hSW_dim)
  let G : Fin c → MvPolynomial (Fin e) K := fun a =>
    ∑ i : Fin N, MvPolynomial.C ((bW a : Fin N → K) i) * F_frob i
  have hG_hom : ∀ a, (G a).IsHomogeneous d₀ := fun a =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin e) ((bW a : Fin N → K) i)).mul (hFfrob_hom i)
  -- Every `F_frob i` lies in `Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G)`
  have hFfrob_mem : ∀ i : Fin N,
      F_frob i ∈ Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G) := by
    intro i
    let e_i : Fin N → K := Pi.single i 1
    have he_mem : e_i ∈ S_J ⊔ S_W := by rw [hSW.sup_eq_top]; trivial
    obtain ⟨vJ, hvJ, vW, hvW, hsum_v⟩ := Submodule.mem_sup.mp he_mem
    obtain ⟨cJ, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := J_rows)).mp hvJ
    have hvW_eq : vW = ∑ a : Fin c, (bW.repr ⟨vW, hvW⟩ a) • (bW a : Fin N → K) := by
      have hsr := congrArg (S_W.subtype : S_W →ₗ[K] (Fin N → K)) (bW.sum_repr ⟨vW, hvW⟩)
      rw [map_sum] at hsr
      simpa using hsr.symm
    have hcomb : F_frob i =
        (∑ j ∈ cJ.support, MvPolynomial.C (cJ j) * H j) +
        (∑ a : Fin c, MvPolynomial.C (bW.repr ⟨vW, hvW⟩ a) * G a) := by
      simp_rw [hH_eq, G, Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm (s := cJ.support), Finset.sum_comm (s := (Finset.univ : Finset (Fin c)))]
      rw [← Finset.sum_add_distrib]
      have hcoord : ∀ l : Fin N,
          ((∑ j ∈ cJ.support, MvPolynomial.C (cJ j * D j (genericCoord p_Z l)) * F_frob l) +
           (∑ a : Fin c, MvPolynomial.C (bW.repr ⟨vW, hvW⟩ a * (bW a : Fin N → K) l) * F_frob l)) =
          MvPolynomial.C (e_i l) * F_frob l := by
        intro l
        simp_rw [← Finset.sum_mul, ← map_sum, ← add_mul, ← map_add]
        congr 2
        have hl := congrFun hsum_v l
        rw [hvW_eq] at hl
        simpa [Finsupp.sum, J_rows, smul_eq_mul] using hl
      simp_rw [hcoord]
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro l _ hli; simp [e_i, hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hcomb]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
    · refine Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ ?_
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)
  have hspan_le : Ideal.span (Set.range F_frob) ≤
      Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hFfrob_mem i
  -- Chain heights: `r ≤ ht(F) ≤ ht(F_K) ≤ ht(F_tilde) + s ≤ ht(F_frob) + s ≤ ht(H) + c + s`
  have h1 : (r : ℕ∞) ≤ (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).height := by
    have hmap : (Ideal.span (Set.range F)).map (MvPolynomial.map (algebraMap k K)) =
        Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i))) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hmap]
    exact hF_ht.trans (ideal_height_le_map_fieldHom (algebraMap k K) _)
  have h2 : (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).height ≤
      (Ideal.span (Set.range F_tilde)).height + s := by
    have hmap : (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).map
        (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) =
        Ideal.span (Set.range F_tilde) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hmap]
    exact height_le_map_restrictAlgHom_add_codim hes V b _
  have h3 : (Ideal.span (Set.range F_tilde)).height ≤ (Ideal.span (Set.range F_frob)).height := by
    have hmap : (Ideal.span (Set.range F_tilde)).map (MvPolynomial.map (frobenius K p)) =
        Ideal.span (Set.range F_frob) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hmap]
    exact ideal_height_le_map_fieldHom (frobenius K p) _
  -- Now bound `ht(span H ⊔ span G) ≤ ht(span H) + c` via `homogeneous_ideal_height_sup_span_le`
  have hH_hom_each : ∀ j : Fin m, (H j).IsHomogeneous d₀ := by
    intro j
    rw [hH_eq j]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin e) (D j (genericCoord p_Z i))).mul (hFfrob_hom i)
  have hH_hom : IsHomogeneousIdeal (Ideal.span (Set.range H)) :=
    isHomogeneousIdeal_span (by rintro _ ⟨j, rfl⟩; exact ⟨d₀, hH_hom_each j⟩)
  have hH_ne_top : Ideal.span (Set.range H) ≠ ⊤ := by
    have hle : Ideal.span (Set.range H) ≤ irrelevantIdeal K e := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, mem_irrelevantIdeal_iff]
      by_contra h0
      have hdeg0 := hH_hom_each j (by rwa [← MvPolynomial.constantCoeff_eq])
      simp at hdeg0
      omega
    exact fun htop => irrelevantIdeal_ne_top e (top_unique (htop ▸ hle))
  let sG : Finset (MvPolynomial (Fin e) K) := Finset.univ.image G
  have hsG_eq : Ideal.span (sG : Set (MvPolynomial (Fin e) K)) = Ideal.span (Set.range G) := by
    simp [sG]
  have hsG_irr : ∀ g ∈ sG, g ∈ irrelevantIdeal K e := by
    intro g hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    rw [mem_irrelevantIdeal_iff]
    by_contra h0
    have hdeg0 := hG_hom a (by rwa [← MvPolynomial.constantCoeff_eq])
    simp at hdeg0
    omega
  have h4 : (Ideal.span (Set.range F_frob)).height ≤ (Ideal.span (Set.range H)).height + c := by
    calc
      (Ideal.span (Set.range F_frob)).height
          ≤ (Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G)).height := Ideal.height_mono hspan_le
      _ = (Ideal.span (Set.range H) ⊔ Ideal.span (sG : Set (MvPolynomial (Fin e) K))).height := by
          rw [hsG_eq]
      _ ≤ (Ideal.span (Set.range H)).height + sG.card :=
          homogeneous_ideal_height_sup_span_le (Ideal.span (Set.range H)) hH_hom hH_ne_top sG hsG_irr
      _ ≤ (Ideal.span (Set.range H)).height + c := by
          gcongr
          exact Finset.card_image_le.trans (by simp)
  have hchain : (r : ℕ∞) ≤ (Ideal.span (Set.range H)).height + (c + s : ℕ) := by
    calc
      (r : ℕ∞) ≤ (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).height := h1
      _ ≤ (Ideal.span (Set.range F_tilde)).height + s := h2
      _ ≤ (Ideal.span (Set.range F_frob)).height + s := by gcongr
      _ ≤ ((Ideal.span (Set.range H)).height + c) + s := by gcongr
      _ = (Ideal.span (Set.range H)).height + (c + s : ℕ) := by push_cast; rw [add_assoc]
  -- Convert `r ≤ ht(H) + (c + s)` to `(r - c - s : ℕ) ≤ ht(H)`
  cases hht : (Ideal.span (Set.range H)).height with
  | top => exact le_top
  | coe n =>
    rw [hht] at hchain
    norm_cast at hchain ⊢
    omega

end CoreHeightBound

/-! ## Section 4: Theorem 9.1(a) — Schmidt Rank and Universal Irreducibility -/

section Theorem9_1a

/-- A homogeneous polynomial of degree 0 is constant. -/
lemma eq_C_of_isHomogeneous_zero {K : Type*} [CommSemiring K] {e : ℕ}
    {f : MvPolynomial (Fin e) K} (hf : f.IsHomogeneous 0) :
    f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · subst hm; exact (MvPolynomial.constantCoeff_eq f).symm
  · by_contra hne
    have hdeg := hf hne
    have hw : Finsupp.weight 1 m = m.degree := by
      change (∑ x ∈ m.support, m x * 1) = ∑ i ∈ m.support, m i
      simp
    rw [hw] at hdeg
    have hm0 : m = 0 := by
      ext i
      have hle : m i ≤ m.degree := by
        change m i ≤ ∑ j ∈ m.support, m j
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      simp only [FunLike.coe_zero, Pi.zero_apply]
      omega
    exact hm hm0

/-- A nonzero homogeneous polynomial `f` of positive degree is not a unit in `K[ξ_1,…,ξ_e]`. -/
lemma not_isUnit_of_isHomogeneous_pos {K : Type*} [Field K] {e d : ℕ}
    (hd : 0 < d) {f : MvPolynomial (Fin e) K} (hf : f.IsHomogeneous d) :
    ¬ IsUnit f := by
  intro hu
  have hmem : f ∈ irrelevantIdeal K e := by
    rw [mem_irrelevantIdeal_iff]
    by_contra h0
    have hdeg0 := hf (by rwa [← MvPolynomial.constantCoeff_eq])
    simp at hdeg0
    omega
  have htop : irrelevantIdeal K e = ⊤ := Ideal.eq_top_of_isUnit_mem _ hmem hu
  exact irrelevantIdeal_ne_top e htop

/-- Every factor of a nonzero homogeneous polynomial in `K[ξ_1,…,ξ_e]` is homogeneous. -/
lemma isHomogeneous_of_mul_isHomogeneous {K : Type*} [Field K] {e d : ℕ}
    {a b : MvPolynomial (Fin e) K} (hab : (a * b).IsHomogeneous d) (h0 : a * b ≠ 0) :
    ∃ da db, da + db = d ∧ a.IsHomogeneous da ∧ b.IsHomogeneous db := by
  classical
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
  let suppDeg (f : MvPolynomial (Fin e) K) : Finset ℕ := f.support.image (fun m => m.degree)
  have hsupp_ne : ∀ {f : MvPolynomial (Fin e) K}, f ≠ 0 → (suppDeg f).Nonempty := fun {f} hf => by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf
    exact ⟨m.degree, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩
  have hcomp_ne : ∀ {f : MvPolynomial (Fin e) K} {n : ℕ},
      n ∈ suppDeg f ↔ MvPolynomial.homogeneousComponent n f ≠ 0 := by
    intro f n
    constructor
    · intro hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      intro hzero
      have := congrArg (fun p : MvPolynomial (Fin e) K => p.coeff m) hzero
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero,
        zero_apply] at this
      exact MvPolynomial.mem_support_iff.mp hm this
    · intro hne
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
      have hcm := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_homogeneousComponent] at hcm
      split_ifs at hcm with hdeg
      · exact Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr hcm, hdeg⟩
      · exact absurd rfl hcm
  let aMin := (suppDeg a).min' (hsupp_ne ha0)
  let aMax := (suppDeg a).max' (hsupp_ne ha0)
  let bMin := (suppDeg b).min' (hsupp_ne hb0)
  let bMax := (suppDeg b).max' (hsupp_ne hb0)
  have hmin_prod : MvPolynomial.homogeneousComponent (aMin + bMin) (a * b) =
      MvPolynomial.homogeneousComponent aMin a * MvPolynomial.homogeneousComponent bMin b := by
    rw [homogeneousComponent_mul_antidiag]
    rw [Finset.sum_eq_single (aMin, bMin)]
    · intro k hk hne
      have hsum : k.1 + k.2 = aMin + bMin := Finset.mem_antidiagonal.mp hk
      by_cases h1 : k.1 < aMin
      · have h0' : MvPolynomial.homogeneousComponent k.1 a = 0 := by
          by_contra hc
          exact absurd (Finset.min'_le _ _ (hcomp_ne.mpr hc)) (by omega)
        simp [h0']
      · have h2 : k.2 < bMin := by
          by_contra hc2
          have : k.1 = aMin ∧ k.2 = bMin := by omega
          exact hne (Prod.ext this.1 this.2)
        have h0' : MvPolynomial.homogeneousComponent k.2 b = 0 := by
          by_contra hc
          exact absurd (Finset.min'_le _ _ (hcomp_ne.mpr hc)) (by omega)
        simp [h0']
    · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (aMin, bMin)).mpr rfl) hnot
  have hmax_prod : MvPolynomial.homogeneousComponent (aMax + bMax) (a * b) =
      MvPolynomial.homogeneousComponent aMax a * MvPolynomial.homogeneousComponent bMax b := by
    rw [homogeneousComponent_mul_antidiag]
    rw [Finset.sum_eq_single (aMax, bMax)]
    · intro k hk hne
      have hsum : k.1 + k.2 = aMax + bMax := Finset.mem_antidiagonal.mp hk
      by_cases h1 : aMax < k.1
      · have h0' : MvPolynomial.homogeneousComponent k.1 a = 0 := by
          by_contra hc
          exact absurd (Finset.le_max' _ _ (hcomp_ne.mpr hc)) (by omega)
        simp [h0']
      · have h2 : bMax < k.2 := by
          by_contra hc2
          have : k.1 = aMax ∧ k.2 = bMax := by omega
          exact hne (Prod.ext this.1 this.2)
        have h0' : MvPolynomial.homogeneousComponent k.2 b = 0 := by
          by_contra hc
          exact absurd (Finset.le_max' _ _ (hcomp_ne.mpr hc)) (by omega)
        simp [h0']
    · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (aMax, bMax)).mpr rfl) hnot
  have hmin_ne : MvPolynomial.homogeneousComponent (aMin + bMin) (a * b) ≠ 0 := by
    rw [hmin_prod]
    exact mul_ne_zero (hcomp_ne.mp (Finset.min'_mem _ _)) (hcomp_ne.mp (Finset.min'_mem _ _))
  have hmax_ne : MvPolynomial.homogeneousComponent (aMax + bMax) (a * b) ≠ 0 := by
    rw [hmax_prod]
    exact mul_ne_zero (hcomp_ne.mp (Finset.max'_mem _ _)) (hcomp_ne.mp (Finset.max'_mem _ _))
  have hmin_eq : aMin + bMin = d := by
    by_contra hne
    rw [homogeneousComponent_of_isHomogeneous hab, ite_eq_right (fun h => absurd h hne)] at hmin_ne
    exact hmin_ne rfl
  have hmax_eq : aMax + bMax = d := by
    by_contra hne
    rw [homogeneousComponent_of_isHomogeneous hab, ite_eq_right (fun h => absurd h hne)] at hmax_ne
    exact hmax_ne rfl
  have ha_le : aMin ≤ aMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hb_le : bMin ≤ bMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have ha_eq : aMin = aMax := by omega
  have hb_eq : bMin = bMax := by omega
  have hw_eq : ∀ m : Fin e →₀ ℕ, Finsupp.weight 1 m = m.degree := fun m => by
    change (∑ x ∈ m.support, m x * 1) = ∑ i ∈ m.support, m i
    simp
  refine ⟨aMin, bMin, hmin_eq, ?_, ?_⟩
  · intro m hm
    have hmem : m.degree ∈ suppDeg a := Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr hm, rfl⟩
    have h1 := Finset.min'_le _ _ hmem
    have h2 := Finset.le_max' _ _ hmem
    rw [hw_eq]
    omega
  · intro m hm
    have hmem : m.degree ∈ suppDeg b := Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr hm, rfl⟩
    have h1 := Finset.min'_le _ _ hmem
    have h2 := Finset.le_max' _ _ hmem
    rw [hw_eq]
    omega

/-- **Theorem 9.1(a)(i) (Schmidt rank lower bound):**
For any integer `k_0 ≥ 1`, if `r - c - s > 2 * k_0`, then `Q_y|_V` cannot be written as
`∑ α : Fin k_0, C_α * A_α` with homogeneous `A_α, C_α ∈ R_0` of positive degrees. -/
theorem univ_fact_schmidt_rank {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ k₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (hr : 2 * k₀ < r - p_Z.height.toNat - s) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    ¬ ∃ (A C : Fin k₀ → MvPolynomial (Fin e) K),
        (∀ α, ∃ dA > 0, (A α).IsHomogeneous dA) ∧
        (∀ α, ∃ dC > 0, (C α).IsHomogeneous dC) ∧
        universalPolyQ p N h e p_Z V b F = ∑ α : Fin k₀, C α * A α := by
  classical
  intro K
  rintro ⟨A, C, hA, hC, hQ_eq⟩
  obtain ⟨D, hD_ht⟩ := exists_derivations_universalPolyQ_height p N h e s r d₀ hd₀ hes p_Z V b F
    hF_hom hF_ht
  let m : ℕ := N - p_Z.height.toNat
  let H : Fin m → MvPolynomial (Fin e) K := fun j =>
    mvPolynomialCoeffDerivation (D j) (universalPolyQ p N h e p_Z V b F)
  let S_AC : Finset (MvPolynomial (Fin e) K) := Finset.univ.image A ∪ Finset.univ.image C
  let I_AC : Ideal (MvPolynomial (Fin e) K) := Ideal.span (S_AC : Set (MvPolynomial (Fin e) K))
  -- Every `H j` lies in `I_AC` by the Leibniz rule
  have hH_mem : ∀ j : Fin m, H j ∈ I_AC := by
    intro j
    change mvPolynomialCoeffDerivation (D j) (universalPolyQ p N h e p_Z V b F) ∈ I_AC
    rw [hQ_eq, map_sum]
    refine I_AC.sum_mem fun α _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine I_AC.add_mem ?_ ?_
    · exact I_AC.mul_mem_right _ (Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem C (Finset.mem_univ α)))))
    · exact I_AC.mul_mem_right _ (Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem A (Finset.mem_univ α)))))
  have hspan_le : Ideal.span (Set.range H) ≤ I_AC := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hH_mem j
  -- `I_AC ≤ irrelevantIdeal K e < ⊤`
  have hI_le_irr : I_AC ≤ irrelevantIdeal K e := by
    rw [Ideal.span_le]
    intro g hg
    rw [Finset.mem_coe, Finset.mem_union] at hg
    have hpos : ∃ d > 0, g.IsHomogeneous d := by
      rcases hg with hgA | hgC
      · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hgA; exact hA α
      · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hgC; exact hC α
    obtain ⟨d, hd, hgh⟩ := hpos
    rw [SetLike.mem_coe, mem_irrelevantIdeal_iff]
    by_contra h0
    have hdeg0 := hgh (by rwa [← MvPolynomial.constantCoeff_eq])
    simp at hdeg0
    omega
  have hI_ne_top : I_AC ≠ ⊤ := fun htop =>
    irrelevantIdeal_ne_top e (top_unique (htop ▸ hI_le_irr))
  -- Krull's height theorem: `I_AC.height ≤ S_AC.card ≤ 2 * k₀`
  have hI_ht : I_AC.height ≤ (2 * k₀ : ℕ) := by
    have hkrull := Ideal.height_span_le_card_of_span_ne_top (s := S_AC) hI_ne_top
    have hcard : S_AC.card ≤ 2 * k₀ := by
      calc
        S_AC.card ≤ (Finset.univ.image A).card + (Finset.univ.image C).card :=
          Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin k₀)).card + (Finset.univ : Finset (Fin k₀)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * k₀ := by simp; omega
    exact hkrull.trans (by exact_mod_cast hcard)
  have hcontra : ((r - p_Z.height.toNat - s : ℕ) : ℕ∞) ≤ (2 * k₀ : ℕ) :=
    hD_ht.trans ((Ideal.height_mono hspan_le).trans hI_ht)
  norm_cast at hcontra
  omega

/-- **Theorem 9.1(a)(ii-Q) (Irreducibility of `Q_y|_V`):**
Whenever `r - c - s ≥ 3`, `Q_y|_V` is irreducible in `R_0 = K[ξ_1,…,ξ_e]`. -/
theorem univ_fact_Q_irreducible {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (hr : 3 ≤ r - p_Z.height.toNat - s) :
    Irreducible (universalPolyQ p N h e p_Z V b F) := by
  let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
  let Q := universalPolyQ p N h e p_Z V b F
  have hQ_hom : Q.IsHomogeneous d₀ := universalPolyQ_isHomogeneous p N h e d₀ p_Z V b F hF_hom
  have hQ_ne : Q ≠ 0 := by
    intro h0
    obtain ⟨D, hD_ht⟩ := exists_derivations_universalPolyQ_height p N h e s r d₀ hd₀ hes p_Z V b F
      hF_hom hF_ht
    have hbot : Ideal.span (Set.range (fun j : Fin (N - p_Z.height.toNat) =>
        mvPolynomialCoeffDerivation (D j) Q)) = ⊥ := by
      rw [eq_bot_iff, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp [h0]
    rw [show universalPolyQ p N h e p_Z V b F = Q from rfl, hbot, Ideal.height_bot] at hD_ht
    norm_cast at hD_ht
    omega
  refine ⟨not_isUnit_of_isHomogeneous_pos (by omega) hQ_hom, ?_⟩
  intro A B hAB
  by_contra hnot
  push Not at hnot
  obtain ⟨hA_nu, hB_nu⟩ := hnot
  have hAB_hom : (A * B).IsHomogeneous d₀ := hAB ▸ hQ_hom
  have hAB_ne : A * B ≠ 0 := hAB ▸ hQ_ne
  obtain ⟨dA, dB, _, hA_hom, hB_hom⟩ := isHomogeneous_of_mul_isHomogeneous hAB_hom hAB_ne
  have hdA_pos : 0 < dA := by
    by_contra h0
    have hdA0 : dA = 0 := by omega
    subst hdA0
    have hA_eq : A = MvPolynomial.C (MvPolynomial.constantCoeff A) :=
      eq_C_of_isHomogeneous_zero hA_hom
    have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAB_ne
    have hc_ne : MvPolynomial.constantCoeff A ≠ 0 := fun hc => hA_ne (by rw [hA_eq, hc, map_zero])
    exact hA_nu (hA_eq ▸ (IsUnit.mk0 _ hc_ne).map MvPolynomial.C)
  have hdB_pos : 0 < dB := by
    by_contra h0
    have hdB0 : dB = 0 := by omega
    subst hdB0
    have hB_eq : B = MvPolynomial.C (MvPolynomial.constantCoeff B) :=
      eq_C_of_isHomogeneous_zero hB_hom
    have hB_ne : B ≠ 0 := right_ne_zero_of_mul hAB_ne
    have hc_ne : MvPolynomial.constantCoeff B ≠ 0 := fun hc => hB_ne (by rw [hB_eq, hc, map_zero])
    exact hB_nu (hB_eq ▸ (IsUnit.mk0 _ hc_ne).map MvPolynomial.C)
  exact univ_fact_schmidt_rank p N h e s r d₀ 1 hd₀ hes p_Z V b F hF_hom hF_ht (by omega)
    ⟨fun _ => B, fun _ => A, fun _ => ⟨dB, hdB_pos, hB_hom⟩, fun _ => ⟨dA, hdA_pos, hA_hom⟩,
      by simp [hAB]⟩

/-- **Theorem 9.1(a)(ii-P) (Irreducibility and degree of `P_y|_V`):**
Whenever `r - c - s ≥ 3`, `P_y|_V` is irreducible in `K[ξ_1,…,ξ_e]` of total degree `p * d_0`. -/
theorem univ_fact_P_irreducible {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (hr : 3 ≤ r - p_Z.height.toNat - s) :
    Irreducible (universalPolyP p N h e p_Z V b F) ∧
      (universalPolyP p N h e p_Z V b F).totalDegree = p * d₀ := by
  let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let P := universalPolyP p N h e p_Z V b F
  let Q := universalPolyQ p N h e p_Z V b F
  have hQ_irred : Irreducible Q :=
    univ_fact_Q_irreducible p N h e s r d₀ hd₀ hes p_Z V b F hF_hom hF_ht hr
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irred
  have hP_map : MvPolynomial.map (frobenius K p) P = Q ^ p :=
    mvPolynomial_map_frobenius_universalPolyP p N h e p_Z V b F
  have hP_hom : P.IsHomogeneous (p * d₀) :=
    universalPolyP_isHomogeneous p N h e d₀ p_Z V b F hF_hom
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hP_ne : P ≠ 0 := by
    intro h0
    have hQ0 : Q ^ p = 0 := by rw [← hP_map, h0, map_zero]
    exact hQ_irred.ne_zero (eq_zero_of_pow_eq_zero hQ0)
  have hP_deg : P.totalDegree = p * d₀ := hP_hom.totalDegree hP_ne
  refine ⟨⟨not_isUnit_of_isHomogeneous_pos (Nat.mul_pos hp_pos (by omega)) hP_hom, ?_⟩, hP_deg⟩
  intro G₁ G₂ hP_eq
  by_contra hnot
  push Not at hnot
  obtain ⟨hG₁_nu, hG₂_nu⟩ := hnot
  -- Map `P = G₁ * G₂` along `MvPolynomial.map (frobenius K p)`
  let φ : MvPolynomial (Fin e) K →+* MvPolynomial (Fin e) K := MvPolynomial.map (frobenius K p)
  have hmul : φ G₁ * φ G₂ = Q ^ p := by rw [← map_mul, ← hP_eq, hP_map]
  -- Since `Q` is prime in a UFD, `φ G₁` divides `Q ^ p`, so `Associated (φ G₁) (Q ^ a)` for some `a ≤ p`
  have hdvd : φ G₁ ∣ Q ^ p := ⟨φ G₂, hmul.symm⟩
  obtain ⟨a, ha_le, hassoc⟩ := (dvd_prime_pow hQ_prime p).mp hdvd
  obtain ⟨u, hu_eq⟩ := hassoc.symm
  -- Cleanly prove `IsUnit f ↔ ∃ c ≠ 0, f = C c` in `K[ξ]`
  have hunit_iff : ∀ f : MvPolynomial (Fin e) K, IsUnit f ↔ ∃ c : K, c ≠ 0 ∧ f = MvPolynomial.C c := by
    intro f
    constructor
    · intro hf
      obtain ⟨v, hv⟩ := hf.exists_right_inv
      have hf0 : f ≠ 0 := hf.ne_zero
      have hhom : (f * v).IsHomogeneous 0 := by rw [hv]; exact MvPolynomial.isHomogeneous_one (Fin e) K
      obtain ⟨df, dv, hsum, hf_hom, _⟩ := isHomogeneous_of_mul_isHomogeneous hhom (by rw [hv]; exact one_ne_zero)
      have hdf0 : df = 0 := by omega
      subst hdf0
      have hfeq : f = MvPolynomial.C (MvPolynomial.constantCoeff f) :=
        eq_C_of_isHomogeneous_zero hf_hom
      refine ⟨MvPolynomial.constantCoeff f, fun hc => hf0 (by rw [hfeq, hc, map_zero]), hfeq⟩
    · rintro ⟨c, hc, rfl⟩
      exact (IsUnit.mk0 c hc).map MvPolynomial.C
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    subst h0
    simp only [pow_zero, one_mul] at hu_eq
    have hunit : IsUnit (φ G₁) := hu_eq ▸ u.isUnit
    obtain ⟨c, hc0, hφeq⟩ := (hunit_iff (φ G₁)).mp hunit
    have hG₁_const : G₁ = MvPolynomial.C (MvPolynomial.constantCoeff G₁) := by
      ext d
      apply frobenius_inj K p
      rw [← MvPolynomial.coeff_map, show MvPolynomial.map (frobenius K p) G₁ = φ G₁ from rfl, hφeq]
      rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [ite_true]
        have h0 := congrArg (fun q : MvPolynomial (Fin e) K => q.coeff 0) hφeq
        simpa [φ, ← MvPolynomial.constantCoeff_eq] using h0.symm
      · simp [hd0]
    have hG₁_ne : G₁ ≠ 0 := by
      intro hg0; rw [hg0, map_zero] at hu_eq; exact u.isUnit.ne_zero hu_eq
    have hcc_ne : MvPolynomial.constantCoeff G₁ ≠ 0 := fun hcc => hG₁_ne (by rw [hG₁_const, hcc, map_zero])
    exact hG₁_nu ((hunit_iff G₁).mpr ⟨_, hcc_ne, hG₁_const⟩)
  have ha_lt : a < p := by
    by_contra hap
    have haeq : a = p := by omega
    rw [haeq] at hu_eq
    rw [← hu_eq, mul_assoc] at hmul
    have hQp_ne : Q ^ p ≠ 0 := pow_ne_zero p hQ_irred.ne_zero
    have hG₂_unit_eq : (u : MvPolynomial (Fin e) K) * φ G₂ = 1 :=
      mul_left_cancel₀ hQp_ne (by rw [hmul, mul_one])
    have hunit : IsUnit (φ G₂) :=
      isUnit_iff_exists_inv.mpr ⟨(u : MvPolynomial (Fin e) K), by rw [mul_comm]; exact hG₂_unit_eq⟩
    obtain ⟨c, hc0, hφeq⟩ := (hunit_iff (φ G₂)).mp hunit
    have hG₂_const : G₂ = MvPolynomial.C (MvPolynomial.constantCoeff G₂) := by
      ext d
      apply frobenius_inj K p
      rw [← MvPolynomial.coeff_map, show MvPolynomial.map (frobenius K p) G₂ = φ G₂ from rfl, hφeq]
      rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [ite_true]
        have h0 := congrArg (fun q : MvPolynomial (Fin e) K => q.coeff 0) hφeq
        simpa [φ, ← MvPolynomial.constantCoeff_eq] using h0.symm
      · simp [hd0]
    have hG₂_ne : G₂ ≠ 0 := by
      intro hg0; rw [hg0, map_zero, mul_zero] at hG₂_unit_eq; exact zero_ne_one hG₂_unit_eq
    have hcc_ne : MvPolynomial.constantCoeff G₂ ≠ 0 := fun hcc => hG₂_ne (by rw [hG₂_const, hcc, map_zero])
    exact hG₂_nu ((hunit_iff G₂).mpr ⟨_, hcc_ne, hG₂_const⟩)
  -- Express unit `u = C c₁` with `c₁ ≠ 0`
  obtain ⟨c₁, hc₁_ne, hu_C⟩ := (hunit_iff (u : MvPolynomial (Fin e) K)).mp u.isUnit
  have hφG₁_eq : φ G₁ = MvPolynomial.C c₁ * Q ^ a := by rw [← hu_eq, hu_C, mul_comm]
  -- Apply derivations `D_j` from `exists_derivations_universalPolyQ_height`
  obtain ⟨D, hD_ht⟩ := exists_derivations_universalPolyQ_height p N h e s r d₀ hd₀ hes p_Z V b F
    hF_hom hF_ht
  let m : ℕ := N - p_Z.height.toNat
  let H : Fin m → MvPolynomial (Fin e) K := fun j => mvPolynomialCoeffDerivation (D j) Q
  have hH_mem : ∀ j : Fin m, H j ∈ Ideal.span {Q} := by
    intro j
    have h0 : mvPolynomialCoeffDerivation (D j) (φ G₁) = 0 :=
      mvPolynomialCoeffDerivation_map_frobenius p (D j) G₁
    rw [hφG₁_eq, Derivation.leibniz, mvPolynomialCoeffDerivation_C, Derivation.leibniz_pow] at h0
    have ha_sub : Q ^ a = Q ^ (a - 1) * Q := by
      rw [← pow_succ, Nat.sub_add_cancel ha_pos]
    have hfact : Q ^ (a - 1) *
        (MvPolynomial.C (D j c₁) * Q + MvPolynomial.C (c₁ * (a : K)) * H j) = 0 := by
      have hsmul : MvPolynomial.C c₁ * ((a : MvPolynomial (Fin e) K) * (Q ^ (a - 1) * H j)) +
          Q ^ a * MvPolynomial.C (D j c₁) = 0 := by
        simpa [H, smul_eq_mul, nsmul_eq_mul] using h0
      rw [ha_sub] at hsmul
      rw [map_mul, map_natCast]
      linear_combination hsmul
    have hQpow_ne : Q ^ (a - 1) ≠ 0 := pow_ne_zero (a - 1) hQ_irred.ne_zero
    have hlin : MvPolynomial.C (D j c₁) * Q + MvPolynomial.C (c₁ * (a : K)) * H j = 0 :=
      (mul_eq_zero.mp hfact).resolve_left hQpow_ne
    have ha_K_ne : (a : K) ≠ 0 := by
      intro hcast
      have hdvd_p : p ∣ a := (CharP.cast_eq_zero_iff K p a).mp hcast
      exact absurd (Nat.le_of_dvd (by omega) hdvd_p) (by omega)
    have hca_ne : c₁ * (a : K) ≠ 0 := mul_ne_zero hc₁_ne ha_K_ne
    have hH_eq_mul : H j = MvPolynomial.C (-(c₁ * (a : K))⁻¹ * D j c₁) * Q := by
      have h1 : MvPolynomial.C (c₁ * (a : K)) * H j = -(MvPolynomial.C (D j c₁) * Q) :=
        eq_neg_of_add_eq_zero_right hlin
      calc
        H j = MvPolynomial.C ((c₁ * (a : K))⁻¹) * (MvPolynomial.C (c₁ * (a : K)) * H j) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hca_ne, map_one, one_mul]
        _ = MvPolynomial.C ((c₁ * (a : K))⁻¹) * -(MvPolynomial.C (D j c₁) * Q) := by rw [h1]
        _ = MvPolynomial.C (-(c₁ * (a : K))⁻¹ * D j c₁) * Q := by
          rw [map_mul, map_neg]; ring
    rw [hH_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton Q))
  have hspan_le : Ideal.span (Set.range H) ≤ Ideal.span {Q} := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hH_mem j
  have hQ_ne_top : Ideal.span {Q} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact hQ_irred.not_isUnit
  have hQ_ht : (Ideal.span {Q}).height ≤ 1 := by
    have := Ideal.height_span_le_card_of_span_ne_top (s := ({Q} : Finset (MvPolynomial (Fin e) K)))
      (by simpa using hQ_ne_top)
    simpa using this
  have hcontra : ((r - p_Z.height.toNat - s : ℕ) : ℕ∞) ≤ 1 :=
    hD_ht.trans ((Ideal.height_mono hspan_le).trans hQ_ht)
  norm_cast at hcontra
  omega

end Theorem9_1a

/-! ## Section 5: Theorem 9.1(b) — High-Codimension Regularity, Graded UFD, Complete Intersection,
and Codimension-2 Non-Reducedness -/

section Theorem9_1b

/-- Quotient of a regular local ring by a non-zero-divisor `x ∈ 𝔪 \ 𝔪²` is a regular local ring. -/
lemma isRegularLocalRing_quotient_of_notMem_sq {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx_mem : x ∈ IsLocalRing.maximalIdeal R)
    (hx_sq : x ∉ IsLocalRing.maximalIdeal R ^ 2)
    (hx_nzd : x ∈ nonZeroDivisors R) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  let S := R ⧸ Ideal.span {x}
  have hx_ne_top : Ideal.span {x} ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have hle : Ideal.span {x} ≤ IsLocalRing.maximalIdeal R :=
        (Ideal.span_singleton_le_iff_mem _).mpr hx_mem
      exact hle (htop.symm ▸ Submodule.mem_top)
    exact IsLocalRing.maximalIdeal.isMaximal R |>.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr hx_ne_top
  have : IsLocalRing S := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap R S) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
  have hdim_eq : ringKrullDim S + 1 = ringKrullDim R :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx_nzd hx_mem
  have hspan_eq := IsLocalRing.spanFinrank_maximalIdeal_add_finrank_eq_of_surjective
    (R := R) (S := S) Ideal.Quotient.mk_surjective
  let M_sub := (Submodule.comap (IsLocalRing.maximalIdeal R).subtype
    (RingHom.ker (algebraMap R S))).map (IsLocalRing.toCotangentSpace R)
  change (IsLocalRing.maximalIdeal S).spanFinrank +
      Module.finrank (IsLocalRing.ResidueField R) M_sub =
    (IsLocalRing.maximalIdeal R).spanFinrank at hspan_eq
  have hx_ker : x ∈ RingHom.ker (algebraMap R S) := by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
  have hx_in_M : IsLocalRing.toCotangentSpace R ⟨x, hx_mem⟩ ∈ M_sub :=
    Submodule.mem_map_of_mem (show (⟨x, hx_mem⟩ : IsLocalRing.maximalIdeal R) ∈
      Submodule.comap (IsLocalRing.maximalIdeal R).subtype (RingHom.ker (algebraMap R S)) from hx_ker)
  have hx_cot_ne : IsLocalRing.toCotangentSpace R ⟨x, hx_mem⟩ ≠ 0 := by
    intro h0
    have hsq : x ∈ IsLocalRing.maximalIdeal R ^ 2 := by
      have := (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal R) ⟨x, hx_mem⟩).mp h0
      simpa [pow_two] using this
    exact hx_sq hsq
  have hfin_pos : 0 < Module.finrank (IsLocalRing.ResidueField R) M_sub := by
    have : Module.Finite R (IsLocalRing.maximalIdeal R) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have : Module.Finite R (IsLocalRing.CotangentSpace R) :=
      Module.Finite.of_surjective (Ideal.toCotangent (IsLocalRing.maximalIdeal R))
        (Ideal.toCotangent_surjective _)
    have : Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) :=
      Module.Finite.of_restrictScalars_finite R (IsLocalRing.ResidueField R)
        (IsLocalRing.CotangentSpace R)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hx_in_M⟩, by simpa using hx_cot_ne⟩
  have hspan_le : (IsLocalRing.maximalIdeal S).spanFinrank + 1 ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
    omega
  have hregR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S ?_
  have hle_wb : (((IsLocalRing.maximalIdeal S).spanFinrank + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim S + 1 := by
    rw [hdim_eq, ← hregR]
    exact_mod_cast hspan_le
  cases hds : ringKrullDim S with
  | bot =>
    exfalso
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim S := ringKrullDim_nonneg_of_nontrivial
    rw [hds] at h0
    exact not_lt_of_ge h0 (WithBot.bot_lt_coe 0)
  | coe d =>
    rw [hds] at hle_wb
    cases d with
    | top => exact le_top
    | coe n =>
      norm_cast at hle_wb ⊢
      omega

/-- Every derivation `D : Derivation k R R` maps `I ^ 2` into `I` for any ideal `I`. -/
lemma derivation_mem_of_mem_sq {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (I : Ideal R) {y : R} (hy : y ∈ I ^ 2) :
    D y ∈ I := by
  rw [pow_two] at hy
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ hb)
  · intro a b ha hb
    rw [map_add]
    exact I.add_mem ha hb

/-- Every field is a regular ring. -/
private lemma isRegularRing_of_field (K : Type*) [Field K] : IsRegularRing K := by
  rw [isRegularRing_iff]
  intro p hp
  have hpbot : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right hp.ne_top
  subst hpbot
  let e : K ≃+* Localization.AtPrime (⊥ : Ideal K) :=
    (IsLocalization.atUnits K (⊥ : Ideal K).primeCompl (S := Localization.AtPrime (⊥ : Ideal K))
      (fun x hx => isUnit_iff_ne_zero.mpr (by simpa [Ideal.mem_primeCompl_iff] using hx))).toRingEquiv
  have : IsField (Localization.AtPrime (⊥ : Ideal K)) :=
    e.symm.toMulEquiv.isField (Field.toIsField K)
  let : Field (Localization.AtPrime (⊥ : Ideal K)) := this.toField
  infer_instance

/-- Canonical ring isomorphism `(Localization.AtPrime Q_p) ⧸ (Q) ≃+* Localization.AtPrime q`
when `q = Q_p.map (mk (span {Q}))`. -/
private def localizationQuotientEquiv {R : Type*} [CommRing R] {Q : R}
    (q : Ideal (R ⧸ Ideal.span {Q})) [q.IsPrime] :
    let Q_p := q.comap (Ideal.Quotient.mk (Ideal.span {Q}))
    haveI : Q_p.IsPrime := Ideal.IsPrime.comap _
    (Localization.AtPrime Q_p ⧸ Ideal.span {algebraMap R (Localization.AtPrime Q_p) Q}) ≃+*
      Localization.AtPrime q := by
  intro Q_p
  let A := R ⧸ Ideal.span {Q}
  let mkQ : R →+* A := Ideal.Quotient.mk (Ideal.span {Q})
  let R_loc := Localization.AtPrime Q_p
  let A_loc := Localization.AtPrime q
  let toA : R →+* A_loc := (algebraMap A A_loc).comp mkQ
  have htoA_unit : ∀ s : Q_p.primeCompl, IsUnit (toA s) := by
    intro s
    have hs : mkQ s ∈ q.primeCompl := by
      change mkQ s ∉ q
      exact s.2
    exact IsLocalization.map_units A_loc ⟨mkQ s, hs⟩
  let fR : R_loc →+* A_loc := IsLocalization.lift htoA_unit
  have hfR_kill : Ideal.span {algebraMap R R_loc Q} ≤ RingHom.ker fR := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change IsLocalization.lift htoA_unit (algebraMap R R_loc Q) = 0
    rw [IsLocalization.lift_eq]
    simp [toA, mkQ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton Q))]
  let fwd : (R_loc ⧸ Ideal.span {algebraMap R R_loc Q}) →+* A_loc :=
    Ideal.Quotient.lift (Ideal.span {algebraMap R R_loc Q}) fR (fun _ hx => hfR_kill hx)
  let mkLoc : R_loc →+* (R_loc ⧸ Ideal.span {algebraMap R R_loc Q}) :=
    Ideal.Quotient.mk (Ideal.span {algebraMap R R_loc Q})
  let toQ : R →+* (R_loc ⧸ Ideal.span {algebraMap R R_loc Q}) :=
    mkLoc.comp (algebraMap R R_loc)
  have htoQ_kill : Ideal.span {Q} ≤ RingHom.ker toQ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let gA : A →+* (R_loc ⧸ Ideal.span {algebraMap R R_loc Q}) :=
    Ideal.Quotient.lift (Ideal.span {Q}) toQ (fun _ hx => htoQ_kill hx)
  have hgA_unit : ∀ s : q.primeCompl, IsUnit (gA s) := by
    intro s
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (s : A)
    have hrQ : r ∈ Q_p.primeCompl := by
      change mkQ r ∉ q
      rw [show mkQ r = (s : A) from hr]
      exact s.2
    rw [← hr]
    change IsUnit (mkLoc (algebraMap R R_loc r))
    exact (IsLocalization.map_units R_loc ⟨r, hrQ⟩).map mkLoc
  let bwd : A_loc →+* (R_loc ⧸ Ideal.span {algebraMap R R_loc Q}) :=
    IsLocalization.lift hgA_unit
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine IsLocalization.ringHom_ext q.primeCompl ?_
    refine Ideal.Quotient.ringHom_ext ?_
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change fwd (bwd (algebraMap A A_loc (mkQ r))) = algebraMap A A_loc (mkQ r)
    rw [show bwd (algebraMap A A_loc (mkQ r)) = gA (mkQ r) from IsLocalization.lift_eq hgA_unit (mkQ r)]
    change fwd (mkLoc (algebraMap R R_loc r)) = toA r
    change fR (algebraMap R R_loc r) = toA r
    exact IsLocalization.lift_eq htoA_unit r
  · refine Ideal.Quotient.ringHom_ext ?_
    refine IsLocalization.ringHom_ext Q_p.primeCompl ?_
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change bwd (fwd (mkLoc (algebraMap R R_loc r))) = mkLoc (algebraMap R R_loc r)
    change bwd (fR (algebraMap R R_loc r)) = mkLoc (algebraMap R R_loc r)
    rw [show fR (algebraMap R R_loc r) = algebraMap A A_loc (mkQ r) from IsLocalization.lift_eq htoA_unit r]
    rw [show bwd (algebraMap A A_loc (mkQ r)) = gA (mkQ r) from IsLocalization.lift_eq hgA_unit (mkQ r)]
    rfl

/-- Abstract helper: if `Q ∈ K[ξ_1,…,ξ_e]` is irreducible and `D_1, …, D_m : Derivation k K K`
satisfy `ht(Q_p) < ht(D_1(Q), …, D_m(Q))` where `Q_p = q.comap mk`, then `Localization.AtPrime q`
is a regular local ring. -/
private lemma isRegularLocalRing_quotient_atPrime_of_deriv_height
    {k K : Type*} [Field k] [Field K] [Algebra k K] {e m : ℕ}
    {Q : MvPolynomial (Fin e) K} (hQ_irred : Irreducible Q)
    (D : Fin m → Derivation k K K)
    (q : Ideal (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})) [q.IsPrime]
    (hht : (q.comap (Ideal.Quotient.mk (Ideal.span {Q}))).height <
      (Ideal.span (Set.range (fun j : Fin m => mvPolynomialCoeffDerivation (D j) Q))).height) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let R₀ := MvPolynomial (Fin e) K
  let Q_p : Ideal R₀ := q.comap (Ideal.Quotient.mk (Ideal.span {Q}))
  have : Q_p.IsPrime := Ideal.IsPrime.comap _
  have hQ_le : Ideal.span {Q} ≤ Q_p := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton Q))]
    exact q.zero_mem
  have : IsRegularRing K := isRegularRing_of_field K
  have : IsRegularRing R₀ := MvPolynomial.isRegularRing_of_isRegularRing K
  let R_loc := Localization.AtPrime Q_p
  have : IsRegularLocalRing R_loc := IsRegularRing.isRegularLocalRing_localization Q_p
  let x : R_loc := algebraMap R₀ R_loc Q
  have hx_mem : x ∈ IsLocalRing.maximalIdeal R_loc := by
    change algebraMap R₀ R_loc Q ∈ IsLocalRing.maximalIdeal R_loc
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q_p R_loc]
    exact Ideal.mem_map_of_mem _ (hQ_le (Ideal.subset_span (Set.mem_singleton Q)))
  have hx_nzd : x ∈ nonZeroDivisors R_loc := by
    have : IsDomain R_loc := IsLocalization.isDomain_localization Q_p.primeCompl_le_nonZeroDivisors
    refine mem_nonZeroDivisors_of_ne_zero fun hx0 => hQ_irred.ne_zero ?_
    exact IsLocalization.injective R_loc Q_p.primeCompl_le_nonZeroDivisors (by simpa [x] using hx0)
  have hx_not_sq : x ∉ IsLocalRing.maximalIdeal R_loc ^ 2 := by
    intro hx_sq
    let H : Fin m → R₀ := fun j => mvPolynomialCoeffDerivation (D j) Q
    have hH_le : Ideal.span (Set.range H) ≤ Q_p := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      let D_loc : Derivation k R_loc R_loc :=
        derivationLocalization Q_p.primeCompl (mvPolynomialCoeffDerivation (D j))
      have hDx : D_loc x ∈ IsLocalRing.maximalIdeal R_loc :=
        derivation_mem_of_mem_sq D_loc (IsLocalRing.maximalIdeal R_loc) hx_sq
      have hDeq : D_loc x = algebraMap R₀ R_loc (H j) :=
        derivationLocalization_algebraMap Q_p.primeCompl (mvPolynomialCoeffDerivation (D j)) Q
      rw [hDeq] at hDx
      have hcomap : (IsLocalRing.maximalIdeal R_loc).comap (algebraMap R₀ R_loc) = Q_p := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q_p R_loc]
        exact IsLocalization.under_map_of_isPrime_disjoint Q_p.primeCompl R_loc inferInstance
          (Set.disjoint_left.mpr fun _ h1 h2 => h1 h2)
      rw [← hcomap]
      exact hDx
    exact absurd ((Ideal.height_mono hH_le).trans_lt' hht) (lt_irrefl _)
  have : IsRegularLocalRing (R_loc ⧸ Ideal.span {x}) :=
    isRegularLocalRing_quotient_of_notMem_sq hx_mem hx_not_sq hx_nzd
  exact IsRegularLocalRing.of_ringEquiv (localizationQuotientEquiv q)

/-- **Theorem 9.1(b)(i) (High-codimension regularity of `A_0 = R_0 ⧸ (Q_y|_V)`):**
Whenever `r - c - s ≥ 5` (in fact `≥ 3`), `A_0` is an integral domain and `A_{0, q}` is a regular
local ring for every prime `q` of `A_0` with `q.height ≤ r - c - s - 2`
(in particular regular in codimension `≤ 3` when `r - c - s ≥ 5`). -/
theorem univ_fact_regular_codim {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (hr : 5 ≤ r - p_Z.height.toNat - s) :
    IsDomain (universalHypersurfaceRing p N h e p_Z V b F) ∧
      ∀ (q : @Ideal (universalHypersurfaceRing p N h e p_Z V b F) CommRing.toCommSemiring.toSemiring)
        [q.IsPrime],
        q.height ≤ ((r - p_Z.height.toNat - s - 2 : ℕ) : ℕ∞) →
        IsRegularLocalRing (Localization.AtPrime q) := by
  let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
  let Q := universalPolyQ p N h e p_Z V b F
  let R₀ := MvPolynomial (Fin e) K
  let A₀ := universalHypersurfaceRing p N h e p_Z V b F
  have hQ_irred : Irreducible Q :=
    univ_fact_Q_irreducible p N h e s r d₀ hd₀ hes p_Z V b F hF_hom hF_ht (by omega)
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irred
  have hspanQ_prime : (Ideal.span {Q}).IsPrime := (Ideal.span_singleton_prime hQ_prime.ne_zero).mpr hQ_prime
  have hA₀_dom : IsDomain A₀ := Ideal.Quotient.isDomain (Ideal.span {Q})
  refine ⟨hA₀_dom, fun q hq_prime hq_ht => ?_⟩
  let Q_p : Ideal R₀ := q.comap (Ideal.Quotient.mk (Ideal.span {Q}))
  have : Q_p.IsPrime := Ideal.IsPrime.comap _
  have hQ_le : Ideal.span {Q} ≤ Q_p := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton Q))]
    exact q.zero_mem
  have hcat := mvPolynomial_prime_height_add_height_quotient K e (Ideal.span {Q}) Q_p hQ_le
  have hmap_eq : Q_p.map (Ideal.Quotient.mk (Ideal.span {Q})) = q :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
  rw [hmap_eq] at hcat
  have hspanQ_ht : (Ideal.span {Q}).height = 1 := by
    refine le_antisymm ?_ ?_
    · have hne : Ideal.span {Q} ≠ ⊤ := by
        rw [ne_eq, Ideal.span_singleton_eq_top]; exact hQ_irred.not_isUnit
      simpa using Ideal.height_span_le_card_of_span_ne_top (s := ({Q} : Finset R₀)) (by simpa using hne)
    · have hbot_lt : (⊥ : Ideal R₀) < Ideal.span {Q} := by
        rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hQ_irred.ne_zero
      have h0 := Ideal.height_strict_mono_of_isPrime (I := (⊥ : Ideal R₀)) (J := Ideal.span {Q}) hbot_lt
      rw [Ideal.height_bot] at h0
      exact Order.add_one_le_of_lt h0
  rw [hspanQ_ht] at hcat
  have hQp_ht : Q_p.height ≤ ((r - p_Z.height.toNat - s - 1 : ℕ) : ℕ∞) := by
    rw [hcat]
    calc
      (1 : ℕ∞) + q.height ≤ 1 + ((r - p_Z.height.toNat - s - 2 : ℕ) : ℕ∞) := by gcongr
      _ = ((r - p_Z.height.toNat - s - 1 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨D, hD_ht⟩ := exists_derivations_universalPolyQ_height p N h e s r d₀ hd₀ hes p_Z V b F
    hF_hom hF_ht
  have hlt : Q_p.height < (Ideal.span (Set.range (fun j : Fin (N - p_Z.height.toNat) =>
      mvPolynomialCoeffDerivation (D j) Q))).height := by
    refine lt_of_le_of_lt hQp_ht (lt_of_lt_of_le ?_ hD_ht)
    norm_cast
    omega
  exact isRegularLocalRing_quotient_atPrime_of_deriv_height hQ_irred D q hlt

/-! ### Graded UFD Lifting & Complete Intersection Property (Theorem 9.1(b)(ii)) -/

section GradedUFD

variable {K : Type*} [Field K] {e d₀ : ℕ} {Q : MvPolynomial (Fin e) K}

/-- The `n`-th homogeneous component projection on `A_0 = K[ξ_1,…,ξ_e] ⧸ (Q)` for homogeneous `Q`. -/
def quotHomogComp (hQ : Q.IsHomogeneous d₀) (n : ℕ) :
    (MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) →ₗ[K]
      (MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) :=
  have hle : (Ideal.span {Q}).restrictScalars K ≤ LinearMap.ker
      ((Ideal.Quotient.mkₐ K (Ideal.span {Q})).toLinearMap.comp (MvPolynomial.homogeneousComponent n)) := by
    intro f hf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    change Ideal.Quotient.mk (Ideal.span {Q}) (MvPolynomial.homogeneousComponent n f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact isHomogeneousIdeal_span (by rintro _ rfl; exact ⟨d₀, hQ⟩) f hf n
  Submodule.liftQ ((Ideal.span {Q}).restrictScalars K)
    ((Ideal.Quotient.mkₐ K (Ideal.span {Q})).toLinearMap.comp (MvPolynomial.homogeneousComponent n))
    hle

@[simp]
lemma quotHomogComp_mk (hQ : Q.IsHomogeneous d₀) (n : ℕ) (f : MvPolynomial (Fin e) K) :
    quotHomogComp hQ n (Ideal.Quotient.mk (Ideal.span {Q}) f) =
      Ideal.Quotient.mk (Ideal.span {Q}) (MvPolynomial.homogeneousComponent n f) :=
  Submodule.liftQ_apply _ _ _

lemma quotHomogComp_mul (hQ : Q.IsHomogeneous d₀) (n : ℕ)
    (a b : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) :
    quotHomogComp hQ n (a * b) =
      ∑ k ∈ Finset.antidiagonal n, quotHomogComp hQ k.1 a * quotHomogComp hQ k.2 b := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, quotHomogComp_mk, homogeneousComponent_mul_antidiag, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, quotHomogComp_mk, quotHomogComp_mk]

lemma quotHomogComp_sum_eq (hQ : Q.IsHomogeneous d₀)
    (a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) :
    ∃ N : ℕ, (∀ n > N, quotHomogComp hQ n a = 0) ∧
      a = ∑ n ∈ Finset.range (N + 1), quotHomogComp hQ n a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨f.totalDegree, fun n hn => ?_, ?_⟩
  · rw [quotHomogComp_mk]
    have h0 : MvPolynomial.homogeneousComponent n f = 0 := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, zero_apply]
      split_ifs with hdeg
      · by_contra hne
        have hle : m.degree ≤ f.totalDegree := by
          rw [MvPolynomial.totalDegree]
          exact Finset.le_sup (f := fun s : Fin e →₀ ℕ => s.sum fun _ c => c)
            (MvPolynomial.mem_support_iff.mpr hne)
        omega
      · rfl
    rw [h0, map_zero]
  · simp_rw [quotHomogComp_mk]
    rw [← map_sum]
    congr 1
    ext m
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hm : m ∈ f.support
    · have hle : m.degree ≤ f.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin e →₀ ℕ => s.sum fun _ c => c) hm
      rw [Finset.sum_eq_single m.degree]
      · simp
      · intro b _ hbm; simp [Ne.symm hbm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs <;> rfl

lemma quotHomogComp_zero_eq_C (hQ : Q.IsHomogeneous d₀)
    (a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) :
    ∃ c : K, quotHomogComp hQ 0 a = Ideal.Quotient.mk (Ideal.span {Q}) (MvPolynomial.C c) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨MvPolynomial.constantCoeff f, ?_⟩
  rw [quotHomogComp_mk]
  congr 1
  have hhom0 : (MvPolynomial.homogeneousComponent 0 f).IsHomogeneous 0 :=
    MvPolynomial.homogeneousComponent_isHomogeneous 0 f
  rw [eq_C_of_isHomogeneous_zero hhom0]
  congr 1
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_homogeneousComponent]
  simp

lemma mem_quotIrrelevant_iff (hQ : Q.IsHomogeneous d₀) (hd₀ : 1 ≤ d₀)
    (a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) :
    a ∈ (irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q})) ↔
      quotHomogComp hQ 0 a = 0 := by
  have hQ_irr : Q ∈ irrelevantIdeal K e := by
    rw [mem_irrelevantIdeal_iff]
    by_contra h0
    have hdeg0 := hQ (by rwa [← MvPolynomial.constantCoeff_eq])
    simp at hdeg0
    omega
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨g, hg, hgf⟩
    have hsub : f - g ∈ Ideal.span {Q} := Ideal.Quotient.eq.mp hgf.symm
    have hf_irr : f ∈ irrelevantIdeal K e := by
      have : f = (f - g) + g := by ring
      rw [this]
      exact Ideal.add_mem _ ((Ideal.span_singleton_le_iff_mem _).mpr hQ_irr hsub) hg
    rw [mem_irrelevantIdeal_iff] at hf_irr
    rw [quotHomogComp_mk]
    have h0 : MvPolynomial.homogeneousComponent 0 f = 0 := by
      have hhom0 : (MvPolynomial.homogeneousComponent 0 f).IsHomogeneous 0 :=
        MvPolynomial.homogeneousComponent_isHomogeneous 0 f
      rw [eq_C_of_isHomogeneous_zero hhom0, MvPolynomial.constantCoeff_eq,
        MvPolynomial.coeff_homogeneousComponent]
      simp [← MvPolynomial.constantCoeff_eq, hf_irr]
    rw [h0, map_zero]
  · intro h0
    rw [quotHomogComp_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
    have hmem_irr : MvPolynomial.homogeneousComponent 0 f ∈ irrelevantIdeal K e :=
      (Ideal.span_singleton_le_iff_mem _).mpr hQ_irr h0
    rw [mem_irrelevantIdeal_iff, MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_homogeneousComponent] at hmem_irr
    simp only [map_zero, ite_true] at hmem_irr
    refine ⟨f, (mem_irrelevantIdeal_iff f).mpr (by rwa [MvPolynomial.constantCoeff_eq]), rfl⟩

lemma isUnit_quotHomogComp_zero_of_notMem (hQ : Q.IsHomogeneous d₀) (hd₀ : 1 ≤ d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}}
    (ha : a ∉ (irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q}))) :
    IsUnit (quotHomogComp hQ 0 a) := by
  obtain ⟨c, hc⟩ := quotHomogComp_zero_eq_C hQ a
  have hc0 : c ≠ 0 := by
    intro h0
    apply ha
    rw [mem_quotIrrelevant_iff hQ hd₀, hc, h0, map_zero, map_zero]
  rw [hc]
  exact ((IsUnit.mk0 c hc0).map MvPolynomial.C).map (Ideal.Quotient.mk (Ideal.span {Q}))

/-- The finite set of degrees in which `a ∈ A_0` has a nonzero homogeneous component. -/
private def quotDegSupport (hQ : Q.IsHomogeneous d₀)
    (a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) : Finset ℕ :=
  letI := Classical.decPred (fun n => quotHomogComp hQ n a ≠ 0)
  let N := Classical.choose (quotHomogComp_sum_eq hQ a)
  (Finset.range (N + 1)).filter (fun n => quotHomogComp hQ n a ≠ 0)

private lemma mem_quotDegSupport_iff (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} {n : ℕ} :
    n ∈ quotDegSupport hQ a ↔ quotHomogComp hQ n a ≠ 0 := by
  simp only [quotDegSupport, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hne
  have hspec := (Classical.choose_spec (quotHomogComp_sum_eq hQ a)).1
  by_contra hgt
  exact hne (hspec n (by omega))

private lemma quotDegSupport_nonempty (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) :
    (quotDegSupport hQ a).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hspec := (Classical.choose_spec (quotHomogComp_sum_eq hQ a)).2
  apply ha
  rw [hspec]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_contra hne
  have hmem : n ∈ quotDegSupport hQ a := (mem_quotDegSupport_iff hQ).mpr hne
  rw [hemp] at hmem
  exact Finset.notMem_empty n hmem

private def quotMinDeg (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) : ℕ :=
  (quotDegSupport hQ a).min' (quotDegSupport_nonempty hQ ha)

private def quotMaxDeg (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) : ℕ :=
  (quotDegSupport hQ a).max' (quotDegSupport_nonempty hQ ha)

private def quotDegSpan (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) : ℕ :=
  quotMaxDeg hQ ha - quotMinDeg hQ ha

private lemma quotHomogComp_minDeg_ne_zero (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) :
    quotHomogComp hQ (quotMinDeg hQ ha) a ≠ 0 :=
  (mem_quotDegSupport_iff hQ).mp (Finset.min'_mem _ _)

private lemma quotHomogComp_maxDeg_ne_zero (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) :
    quotHomogComp hQ (quotMaxDeg hQ ha) a ≠ 0 :=
  (mem_quotDegSupport_iff hQ).mp (Finset.max'_mem _ _)

private lemma quotHomogComp_eq_zero_of_lt_minDeg (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) {n : ℕ}
    (hn : n < quotMinDeg hQ ha) : quotHomogComp hQ n a = 0 := by
  by_contra hne
  unfold quotMinDeg at hn
  exact absurd (Finset.min'_le _ _ ((mem_quotDegSupport_iff hQ).mpr hne)) (by omega)

private lemma quotHomogComp_eq_zero_of_gt_maxDeg (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) {n : ℕ}
    (hn : quotMaxDeg hQ ha < n) : quotHomogComp hQ n a = 0 := by
  by_contra hne
  unfold quotMaxDeg at hn
  exact absurd (Finset.le_max' _ _ ((mem_quotDegSupport_iff hQ).mpr hne)) (by omega)

private lemma quotMinDeg_le_maxDeg (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) :
    quotMinDeg hQ ha ≤ quotMaxDeg hQ ha :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)

private lemma quotMinDeg_mul (hQ : Q.IsHomogeneous d₀)
    [IsDomain (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})]
    {a b : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) (hb : b ≠ 0) :
    quotMinDeg hQ (mul_ne_zero ha hb) = quotMinDeg hQ ha + quotMinDeg hQ hb := by
  have hcomp : quotHomogComp hQ (quotMinDeg hQ ha + quotMinDeg hQ hb) (a * b) =
      quotHomogComp hQ (quotMinDeg hQ ha) a * quotHomogComp hQ (quotMinDeg hQ hb) b := by
    rw [quotHomogComp_mul, Finset.sum_eq_single (quotMinDeg hQ ha, quotMinDeg hQ hb)]
    · intro k hk hne
      have hsum : k.1 + k.2 = quotMinDeg hQ ha + quotMinDeg hQ hb := Finset.mem_antidiagonal.mp hk
      by_cases h1 : k.1 < quotMinDeg hQ ha
      · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ ha h1, zero_mul]
      · have h2 : k.2 < quotMinDeg hQ hb := by
          by_contra hc; exact hne (Prod.ext (by omega) (by omega))
        rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hb h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (quotMinDeg hQ ha, quotMinDeg hQ hb)).mpr rfl) hnot
  have hne : quotHomogComp hQ (quotMinDeg hQ ha + quotMinDeg hQ hb) (a * b) ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero (quotHomogComp_minDeg_ne_zero hQ ha) (quotHomogComp_minDeg_ne_zero hQ hb)
  refine le_antisymm (Finset.min'_le _ _ ((mem_quotDegSupport_iff hQ).mpr hne)) ?_
  by_contra hlt
  have h0 : quotHomogComp hQ (quotMinDeg hQ (mul_ne_zero ha hb)) (a * b) = 0 := by
    rw [quotHomogComp_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hsum : k.1 + k.2 = quotMinDeg hQ (mul_ne_zero ha hb) := Finset.mem_antidiagonal.mp hk
    by_cases h1 : k.1 < quotMinDeg hQ ha
    · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ ha h1, zero_mul]
    · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hb (by omega), mul_zero]
  exact quotHomogComp_minDeg_ne_zero hQ (mul_ne_zero ha hb) h0

private lemma quotMaxDeg_mul (hQ : Q.IsHomogeneous d₀)
    [IsDomain (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})]
    {a b : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) (hb : b ≠ 0) :
    quotMaxDeg hQ (mul_ne_zero ha hb) = quotMaxDeg hQ ha + quotMaxDeg hQ hb := by
  have hcomp : quotHomogComp hQ (quotMaxDeg hQ ha + quotMaxDeg hQ hb) (a * b) =
      quotHomogComp hQ (quotMaxDeg hQ ha) a * quotHomogComp hQ (quotMaxDeg hQ hb) b := by
    rw [quotHomogComp_mul, Finset.sum_eq_single (quotMaxDeg hQ ha, quotMaxDeg hQ hb)]
    · intro k hk hne
      have hsum : k.1 + k.2 = quotMaxDeg hQ ha + quotMaxDeg hQ hb := Finset.mem_antidiagonal.mp hk
      by_cases h1 : quotMaxDeg hQ ha < k.1
      · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ ha h1, zero_mul]
      · have h2 : quotMaxDeg hQ hb < k.2 := by
          by_contra hc; exact hne (Prod.ext (by omega) (by omega))
        rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hb h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (quotMaxDeg hQ ha, quotMaxDeg hQ hb)).mpr rfl) hnot
  have hne : quotHomogComp hQ (quotMaxDeg hQ ha + quotMaxDeg hQ hb) (a * b) ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero (quotHomogComp_maxDeg_ne_zero hQ ha) (quotHomogComp_maxDeg_ne_zero hQ hb)
  refine le_antisymm ?_ (Finset.le_max' _ _ ((mem_quotDegSupport_iff hQ).mpr hne))
  by_contra hgt
  have h0 : quotHomogComp hQ (quotMaxDeg hQ (mul_ne_zero ha hb)) (a * b) = 0 := by
    rw [quotHomogComp_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hsum : k.1 + k.2 = quotMaxDeg hQ (mul_ne_zero ha hb) := Finset.mem_antidiagonal.mp hk
    by_cases h1 : quotMaxDeg hQ ha < k.1
    · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ ha h1, zero_mul]
    · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hb (by omega), mul_zero]
  exact quotHomogComp_maxDeg_ne_zero hQ (mul_ne_zero ha hb) h0

private lemma quotDegSpan_mul (hQ : Q.IsHomogeneous d₀)
    [IsDomain (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})]
    {a b : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) (hb : b ≠ 0) :
    quotDegSpan hQ (mul_ne_zero ha hb) = quotDegSpan hQ ha + quotDegSpan hQ hb := by
  unfold quotDegSpan
  rw [quotMaxDeg_mul hQ ha hb, quotMinDeg_mul hQ ha hb]
  have h1 := quotMinDeg_le_maxDeg hQ ha
  have h2 := quotMinDeg_le_maxDeg hQ hb
  omega

private lemma quotHomogComp_self_of_span_zero (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} (ha : a ≠ 0) (hspan : quotDegSpan hQ ha = 0) :
    quotHomogComp hQ (quotMaxDeg hQ ha) a = a := by
  have heq : quotMinDeg hQ ha = quotMaxDeg hQ ha := by
    have := quotMinDeg_le_maxDeg hQ ha
    unfold quotDegSpan at hspan
    omega
  obtain ⟨N, hN_zero, hN_sum⟩ := quotHomogComp_sum_eq hQ a
  conv_rhs => rw [hN_sum]
  symm
  rw [Finset.sum_eq_single (quotMaxDeg hQ ha)]
  · intro b _ hne
    by_cases hlt : b < quotMinDeg hQ ha
    · exact quotHomogComp_eq_zero_of_lt_minDeg hQ ha hlt
    · exact quotHomogComp_eq_zero_of_gt_maxDeg hQ ha (by omega)
  · intro hnot
    exfalso
    exact quotHomogComp_maxDeg_ne_zero hQ ha (hN_zero _ (by
      rw [Finset.mem_range] at hnot; omega))

private lemma quotDegSpan_quotHomogComp_eq_zero (hQ : Q.IsHomogeneous d₀)
    {a : MvPolynomial (Fin e) K ⧸ Ideal.span {Q}} {d : ℕ}
    (hcomp : quotHomogComp hQ d a ≠ 0) :
    quotDegSpan hQ hcomp = 0 ∧ quotMaxDeg hQ hcomp = d := by
  have honly : ∀ n, quotHomogComp hQ n (quotHomogComp hQ d a) =
      if n = d then quotHomogComp hQ d a else 0 := by
    intro n
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotHomogComp_mk, quotHomogComp_mk,
      homogeneousComponent_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous d f)]
    split_ifs <;> simp
  have hmem : d ∈ quotDegSupport hQ (quotHomogComp hQ d a) := by
    rw [mem_quotDegSupport_iff, honly, ite_eq_left rfl]
    exact hcomp
  have hall : ∀ n ∈ quotDegSupport hQ (quotHomogComp hQ d a), n = d := by
    intro n hn
    rw [mem_quotDegSupport_iff, honly] at hn
    by_contra hne
    rw [ite_eq_right (fun h => absurd h hne)] at hn
    exact hn rfl
  have hmin : quotMinDeg hQ hcomp = d := hall _ (Finset.min'_mem _ _)
  have hmax : quotMaxDeg hQ hcomp = d := hall _ (Finset.max'_mem _ _)
  exact ⟨by unfold quotDegSpan; omega, hmax⟩

lemma isPrime_quotIrrelevant (hQ : Q.IsHomogeneous d₀) (hd₀ : 1 ≤ d₀) :
    ((irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q}))).IsPrime := by
  let A₀ := MvPolynomial (Fin e) K ⧸ Ideal.span {Q}
  let m₀ : Ideal A₀ := (irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q}))
  have hm₀_max : m₀.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, fun J x hle hx_not hxJ => ?_⟩
    · intro h1
      rw [mem_quotIrrelevant_iff hQ hd₀] at h1
      have h10 : quotHomogComp hQ 0 (1 : A₀) = 1 := by
        change Ideal.Quotient.mk (Ideal.span {Q}) (MvPolynomial.homogeneousComponent 0 1) = 1
        rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_one (Fin e) K),
          ite_eq_left rfl]
        rfl
      rw [h10] at h1
      have h1Q : (1 : MvPolynomial (Fin e) K) ∈ Ideal.span {Q} :=
        Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hQ_irr : Q ∈ irrelevantIdeal K e := by
        rw [mem_irrelevantIdeal_iff]
        by_contra h0
        have hdeg0 := hQ (by rwa [← MvPolynomial.constantCoeff_eq])
        simp at hdeg0
        omega
      have h1_irr : (1 : MvPolynomial (Fin e) K) ∈ irrelevantIdeal K e :=
        (Ideal.span_singleton_le_iff_mem _).mpr hQ_irr h1Q
      exact irrelevantIdeal_ne_top e (Ideal.eq_top_of_isUnit_mem _ h1_irr isUnit_one)
    · have hdiff : x - quotHomogComp hQ 0 x ∈ m₀ := by
        rw [mem_quotIrrelevant_iff hQ hd₀, map_sub]
        have h00 : quotHomogComp hQ 0 (quotHomogComp hQ 0 x) = quotHomogComp hQ 0 x := by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [quotHomogComp_mk, quotHomogComp_mk,
            homogeneousComponent_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous 0 f),
            ite_eq_left rfl]
        rw [h00, sub_self]
      have hx0_in_J : quotHomogComp hQ 0 x ∈ J := by
        have : quotHomogComp hQ 0 x = x - (x - quotHomogComp hQ 0 x) := by ring
        rw [this]
        exact J.sub_mem hxJ (hle hdiff)
      have hu : IsUnit (quotHomogComp hQ 0 x) := isUnit_quotHomogComp_zero_of_notMem hQ hd₀ hx_not
      have h1J : (1 : A₀) ∈ J := by
        rw [← hu.val_inv_mul]
        exact J.mul_mem_left _ hx0_in_J
      exact h1J
  exact hm₀_max.isPrime

/-- **Graded UFD lifting (Theorem 9.1(b)(ii), Part 1):**
If `A_0 = K[ξ_1,…,ξ_e] ⧸ (Q)` is a domain (`Q` homogeneous of degree `d_0 ≥ 1`) whose localization
at the irrelevant maximal ideal `𝔪_0` is a UFD, then every homogeneous height-1 prime of `A_0` is
principal and generated by a homogeneous element of positive degree. -/
theorem homog_height_one_prime_isPrincipal_of_loc_ufd
    (hQ : Q.IsHomogeneous d₀) (hd₀ : 1 ≤ d₀)
    [IsDomain (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})]
    [((irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q}))).IsPrime]
    (A_loc : Type*) [CommRing A_loc] [IsDomain A_loc]
    [Algebra (MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) A_loc]
    [IsLocalization.AtPrime A_loc ((irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q})))]
    [UniqueFactorizationMonoid A_loc]
    (P : Ideal (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})) [P.IsPrime]
    (hP_hom : IsHomogeneousQuotientIdeal (Ideal.span {Q}) P)
    (hP_ht : P.height = 1) :
    ∃ (F : MvPolynomial (Fin e) K) (dF : ℕ), 0 < dF ∧ F.IsHomogeneous dF ∧
      P = Ideal.span {Ideal.Quotient.mk (Ideal.span {Q}) F} := by
  let A₀ := MvPolynomial (Fin e) K ⧸ Ideal.span {Q}
  let mkQ : MvPolynomial (Fin e) K →+* A₀ := Ideal.Quotient.mk (Ideal.span {Q})
  let m₀ : Ideal A₀ := (irrelevantIdeal K e).map mkQ
  -- Since `P` is homogeneous and proper, `P ≤ m₀`
  have hP_le_m₀ : P ≤ m₀ := by
    have hcomap_ne_top : P.comap mkQ ≠ ⊤ := by
      intro htop
      exact (Ideal.IsPrime.ne_top ‹P.IsPrime›) (by
        rw [← Ideal.map_comap_of_surjective mkQ Ideal.Quotient.mk_surjective P, htop,
          Ideal.map_top])
    have hle : P.comap mkQ ≤ irrelevantIdeal K e :=
      isHomogeneousIdeal_le_irrelevantIdeal hP_hom hcomap_ne_top
    rw [← Ideal.map_comap_of_surjective mkQ Ideal.Quotient.mk_surjective P]
    exact Ideal.map_mono hle
  -- `P` maps to a height-1 prime in `A_loc`
  have hdisj : Disjoint (m₀.primeCompl : Set A₀) (P : Set A₀) :=
    Set.disjoint_left.mpr fun x hxm hxP => hxm (hP_le_m₀ hxP)
  have hPloc_prime : (P.map (algebraMap A₀ A_loc)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m₀.primeCompl A_loc P inferInstance hdisj
  have hPloc_ht : (P.map (algebraMap A₀ A_loc)).height = 1 := by
    have h1 := IsLocalization.height_under m₀.primeCompl (P.map (algebraMap A₀ A_loc))
    rw [IsLocalization.under_map_of_isPrime_disjoint m₀.primeCompl A_loc inferInstance hdisj] at h1
    rw [← h1, hP_ht]
  -- By UFD property of `A_loc`, `P A_loc = Ideal.span {g}`
  obtain ⟨g, hg_gen⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hPloc_ht
  obtain ⟨⟨f, s_g⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl g
  dsimp only at hg_gen
  have hf_mem : f ∈ P := by
    have h1 : algebraMap A₀ A_loc f ∈ P.map (algebraMap A₀ A_loc) := by
      have hmk : IsLocalization.mk' A_loc f s_g ∈ P.map (algebraMap A₀ A_loc) := by
        rw [hg_gen]; exact Ideal.subset_span (Set.mem_singleton _)
      have hmul : algebraMap A₀ A_loc f = algebraMap A₀ A_loc s_g * IsLocalization.mk' A_loc f s_g := by
        rw [mul_comm, IsLocalization.mk'_spec]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ hmk
    have hcomap : (P.map (algebraMap A₀ A_loc)).comap (algebraMap A₀ A_loc) = P :=
      IsLocalization.under_map_of_isPrime_disjoint m₀.primeCompl A_loc inferInstance hdisj
    rw [← hcomap]; exact h1
  have hf_ne : f ≠ 0 := by
    intro h0
    have hPbot : P.map (algebraMap A₀ A_loc) = ⊥ := by
      rw [hg_gen, h0, IsLocalization.mk'_zero, Ideal.span_singleton_eq_bot]
    rw [hPbot, Ideal.height_bot] at hPloc_ht
    exact zero_ne_one hPloc_ht
  have hP_loc_eq_f : P.map (algebraMap A₀ A_loc) = Ideal.span {algebraMap A₀ A_loc f} := by
    rw [hg_gen]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      have hu : IsUnit (algebraMap A₀ A_loc s_g) := IsLocalization.map_units A_loc s_g
      have hmk : IsLocalization.mk' A_loc f s_g = ((hu.unit⁻¹ : A_locˣ) : A_loc) * algebraMap A₀ A_loc f := by
        apply hu.mul_left_cancel
        rw [← mul_assoc, hu.mul_val_inv, one_mul, mul_comm, IsLocalization.mk'_spec]
      rw [hmk]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmul : algebraMap A₀ A_loc f = algebraMap A₀ A_loc s_g * IsLocalization.mk' A_loc f s_g := by
        rw [mul_comm, IsLocalization.mk'_spec]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  -- Take lowest-degree nonzero homogeneous component `f₀` of `f`
  let dF := quotMinDeg hQ hf_ne
  let f₀ : A₀ := quotHomogComp hQ dF f
  have hf₀_ne : f₀ ≠ 0 := quotHomogComp_minDeg_ne_zero hQ hf_ne
  have hP_comp : ∀ x ∈ P, ∀ n, quotHomogComp hQ n x ∈ P := by
    intro x hx n
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotHomogComp_mk]
    exact hP_hom p hx n
  have hf₀_mem : f₀ ∈ P := hP_comp f hf_mem dF
  have hdF_pos : 0 < dF := by
    by_contra h0
    have hd0 : dF = 0 := by omega
    have hf₀_m₀ : f₀ ∈ m₀ := hP_le_m₀ hf₀_mem
    rw [mem_quotIrrelevant_iff hQ hd₀] at hf₀_m₀
    have hcomp0 : quotHomogComp hQ 0 f₀ = f₀ := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
      have hf0_eq : f₀ = quotHomogComp hQ 0 (mkQ p) := by
        change quotHomogComp hQ dF (mkQ p) = quotHomogComp hQ 0 (mkQ p)
        rw [hd0]
      rw [hf0_eq]
      change mkQ (MvPolynomial.homogeneousComponent 0 (MvPolynomial.homogeneousComponent 0 p)) =
        mkQ (MvPolynomial.homogeneousComponent 0 p)
      rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous 0 p),
        ite_eq_left rfl]
    rw [hcomp0] at hf₀_m₀
    exact hf₀_ne hf₀_m₀
  -- Show `P A_loc = Ideal.span {algebraMap f₀}`
  have hP_loc_eq_f₀ : P.map (algebraMap A₀ A_loc) = Ideal.span {algebraMap A₀ A_loc f₀} := by
    have hf₀_in : algebraMap A₀ A_loc f₀ ∈ Ideal.span {algebraMap A₀ A_loc f} := by
      rw [← hP_loc_eq_f]; exact Ideal.mem_map_of_mem _ hf₀_mem
    rw [Ideal.mem_span_singleton] at hf₀_in
    obtain ⟨q_elt, hq_elt⟩ := hf₀_in
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl q_elt
    dsimp only at hq_elt
    have hmul_loc : algebraMap A₀ A_loc ((s : A₀) * f₀) = algebraMap A₀ A_loc (a * f) := by
      rw [map_mul, map_mul, hq_elt]
      calc
        algebraMap A₀ A_loc s * (algebraMap A₀ A_loc f * IsLocalization.mk' A_loc a s)
            = algebraMap A₀ A_loc f * (IsLocalization.mk' A_loc a s * algebraMap A₀ A_loc s) := by ring
        _ = algebraMap A₀ A_loc f * algebraMap A₀ A_loc a := by rw [IsLocalization.mk'_spec]
        _ = algebraMap A₀ A_loc a * algebraMap A₀ A_loc f := by ring
    have hmul_eq : (s : A₀) * f₀ = a * f :=
      IsLocalization.injective A_loc m₀.primeCompl_le_nonZeroDivisors hmul_loc
    -- Compare homogeneous component of degree `dF`
    have hcomp_eq := congrArg (quotHomogComp hQ dF) hmul_eq
    have hlhs : quotHomogComp hQ dF ((s : A₀) * f₀) = quotHomogComp hQ 0 (s : A₀) * f₀ := by
      rw [quotHomogComp_mul, Finset.sum_eq_single (0, dF)]
      · congr 1
        have h1 := quotHomogComp_self_of_span_zero hQ hf₀_ne
          (quotDegSpan_quotHomogComp_eq_zero hQ hf₀_ne).1
        rwa [(quotDegSpan_quotHomogComp_eq_zero hQ hf₀_ne).2] at h1
      · intro k hk hne
        have hsum : k.1 + k.2 = dF := Finset.mem_antidiagonal.mp hk
        have hkd : k.2 ≠ dF := fun h2 => hne (Prod.ext (by omega) h2)
        have h0 : quotHomogComp hQ k.2 f₀ = 0 := by
          have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hf₀_ne
          have hmn : quotMinDeg hQ hf₀_ne = dF := by
            have := quotMinDeg_le_maxDeg hQ hf₀_ne; unfold quotDegSpan at hsp; omega
          by_cases hlt : k.2 < dF
          · exact quotHomogComp_eq_zero_of_lt_minDeg hQ hf₀_ne (by omega)
          · exact quotHomogComp_eq_zero_of_gt_maxDeg hQ hf₀_ne (by omega)
        rw [h0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (0, dF)).mpr (zero_add dF)) hnot
    have hrhs : quotHomogComp hQ dF (a * f) = quotHomogComp hQ 0 a * f₀ := by
      rw [quotHomogComp_mul, Finset.sum_eq_single (0, dF)]
      · intro k hk hne
        have hsum : k.1 + k.2 = dF := Finset.mem_antidiagonal.mp hk
        have hne2 : k.2 ≠ dF := fun h2 => hne (Prod.ext (by omega) h2)
        have hlt : k.2 < dF := by omega
        rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hf_ne hlt, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (0, dF)).mpr (zero_add dF)) hnot
    rw [hlhs, hrhs] at hcomp_eq
    have ha0_eq : quotHomogComp hQ 0 a = quotHomogComp hQ 0 (s : A₀) :=
      (mul_right_cancel₀ hf₀_ne hcomp_eq).symm
    have ha_not_m₀ : a ∈ m₀.primeCompl := by
      change a ∉ m₀
      rw [mem_quotIrrelevant_iff hQ hd₀, ha0_eq, ← mem_quotIrrelevant_iff hQ hd₀]
      exact s.2
    rw [hP_loc_eq_f]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      have hu : IsUnit (algebraMap A₀ A_loc a) := IsLocalization.map_units A_loc ⟨a, ha_not_m₀⟩
      have hf_eq : algebraMap A₀ A_loc f = ((hu.unit⁻¹ : A_locˣ) : A_loc) * algebraMap A₀ A_loc s *
          algebraMap A₀ A_loc f₀ := by
        apply hu.mul_left_cancel
        rw [← mul_assoc, ← mul_assoc, hu.mul_val_inv, one_mul, ← map_mul, ← map_mul, hmul_eq]
      rw [hf_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_singleton_le_iff_mem, ← hP_loc_eq_f]
      exact Ideal.mem_map_of_mem _ hf₀_mem
  -- Now prove `P = Ideal.span {f₀}` by degree comparison on homogeneous elements of `P`
  have hP_eq_f₀ : P = Ideal.span {f₀} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hf₀_mem)
    intro x hx
    obtain ⟨N, _, hsum⟩ := quotHomogComp_sum_eq hQ x
    rw [hsum]
    refine Ideal.sum_mem _ fun d _ => ?_
    let g := quotHomogComp hQ d x
    change g ∈ Ideal.span {f₀}
    have hg_mem : g ∈ P := hP_comp x hx d
    by_cases hg0 : g = 0
    · rw [hg0]; exact Ideal.zero_mem _
    have hg_loc : algebraMap A₀ A_loc g ∈ Ideal.span {algebraMap A₀ A_loc f₀} := by
      rw [← hP_loc_eq_f₀]; exact Ideal.mem_map_of_mem _ hg_mem
    rw [Ideal.mem_span_singleton] at hg_loc
    obtain ⟨q_elt, hq_elt⟩ := hg_loc
    obtain ⟨⟨h_elt, s⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl q_elt
    dsimp only at hq_elt
    have hmul_loc : algebraMap A₀ A_loc ((s : A₀) * g) = algebraMap A₀ A_loc (h_elt * f₀) := by
      rw [map_mul, map_mul, hq_elt]
      calc
        algebraMap A₀ A_loc s * (algebraMap A₀ A_loc f₀ * IsLocalization.mk' A_loc h_elt s)
            = algebraMap A₀ A_loc f₀ * (IsLocalization.mk' A_loc h_elt s * algebraMap A₀ A_loc s) := by ring
        _ = algebraMap A₀ A_loc f₀ * algebraMap A₀ A_loc h_elt := by rw [IsLocalization.mk'_spec]
        _ = algebraMap A₀ A_loc h_elt * algebraMap A₀ A_loc f₀ := by ring
    have hmul_eq : (s : A₀) * g = h_elt * f₀ :=
      IsLocalization.injective A_loc m₀.primeCompl_le_nonZeroDivisors hmul_loc
    have hcomp_eq := congrArg (quotHomogComp hQ d) hmul_eq
    have hlhs : quotHomogComp hQ d ((s : A₀) * g) = quotHomogComp hQ 0 (s : A₀) * g := by
      rw [quotHomogComp_mul, Finset.sum_eq_single (0, d)]
      · congr 1
        have h1 := quotHomogComp_self_of_span_zero hQ hg0 (quotDegSpan_quotHomogComp_eq_zero hQ hg0).1
        rwa [(quotDegSpan_quotHomogComp_eq_zero hQ hg0).2] at h1
      · intro k hk hne
        have hsum_k : k.1 + k.2 = d := Finset.mem_antidiagonal.mp hk
        have hkd : k.2 ≠ d := fun h2 => hne (Prod.ext (by omega) h2)
        have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hg0
        have hmn : quotMinDeg hQ hg0 = d := by
          have := quotMinDeg_le_maxDeg hQ hg0; unfold quotDegSpan at hsp; omega
        by_cases hlt : k.2 < d
        · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hg0 (by omega), mul_zero]
        · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hg0 (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (0, d)).mpr (zero_add d)) hnot
    have hrhs_mem : quotHomogComp hQ d (h_elt * f₀) ∈ Ideal.span {f₀} := by
      rw [quotHomogComp_mul]
      refine Ideal.sum_mem _ fun k _ => ?_
      have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hf₀_ne
      have hmn : quotMinDeg hQ hf₀_ne = dF := by
        have := quotMinDeg_le_maxDeg hQ hf₀_ne; unfold quotDegSpan at hsp; omega
      by_cases hkd : k.2 = dF
      · rw [hkd]
        have hf₀_self : quotHomogComp hQ dF f₀ = f₀ := by
          have h1 := quotHomogComp_self_of_span_zero hQ hf₀_ne hsp
          rwa [hmx] at h1
        rw [hf₀_self]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f₀))
      · by_cases hlt : k.2 < dF
        · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hf₀_ne (by omega), mul_zero]; exact Ideal.zero_mem _
        · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hf₀_ne (by omega), mul_zero]; exact Ideal.zero_mem _
    rw [hlhs] at hcomp_eq
    have hu : IsUnit (quotHomogComp hQ 0 (s : A₀)) :=
      isUnit_quotHomogComp_zero_of_notMem hQ hd₀ s.2
    have hg_eq : g = ((hu.unit⁻¹ : A₀ˣ) : A₀) * quotHomogComp hQ d (h_elt * f₀) := by
      rw [← hcomp_eq, ← mul_assoc, hu.val_inv_mul, one_mul]
    rw [hg_eq]
    exact Ideal.mul_mem_left _ _ hrhs_mem
  -- Lift `f₀` to a homogeneous polynomial `F` of degree `dF`
  obtain ⟨f_lift, hf_lift⟩ := Ideal.Quotient.mk_surjective f
  let F := MvPolynomial.homogeneousComponent dF f_lift
  refine ⟨F, dF, hdF_pos, MvPolynomial.homogeneousComponent_isHomogeneous dF f_lift, ?_⟩
  have hF_mk : mkQ F = f₀ := by
    change mkQ (MvPolynomial.homogeneousComponent dF f_lift) = quotHomogComp hQ dF f
    rw [← hf_lift, quotHomogComp_mk]
  rwa [hF_mk]

/-- **Graded UFD lifting (Theorem 9.1(b)(ii), Part 2):**
If `A_0 = K[ξ_1,…,ξ_e] ⧸ (Q)` is a domain (`Q` homogeneous of degree `d_0 ≥ 1`) whose localization
at the irrelevant maximal ideal `𝔪_0` is a UFD, then `A_0` itself is a UFD! -/
theorem ufd_of_loc_irrelevant_ufd
    (hQ : Q.IsHomogeneous d₀) (hd₀ : 1 ≤ d₀)
    [IsDomain (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})]
    [((irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q}))).IsPrime]
    (A_loc : Type*) [CommRing A_loc] [IsDomain A_loc]
    [Algebra (MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) A_loc]
    [IsLocalization.AtPrime A_loc ((irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q})))]
    [UniqueFactorizationMonoid A_loc] :
    UniqueFactorizationMonoid (MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) := by
  classical
  let A₀ := MvPolynomial (Fin e) K ⧸ Ideal.span {Q}
  let mkQ : MvPolynomial (Fin e) K →+* A₀ := Ideal.Quotient.mk (Ideal.span {Q})
  let m₀ : Ideal A₀ := (irrelevantIdeal K e).map mkQ
  -- Step 1: Every nonzero homogeneous element `s` (`quotDegSpan hQ hs = 0`) factors as
  -- a unit times a list of homogeneous prime elements (each of degree ≥ 1).
  have hfactor : ∀ (D : ℕ) (s : A₀) (hs : s ≠ 0),
      quotDegSpan hQ hs = 0 → quotMaxDeg hQ hs ≤ D →
      ∃ (u : A₀ˣ) (ps : List A₀),
        (∀ π ∈ ps, Prime π ∧ ∃ (hπ : π ≠ 0), quotDegSpan hQ hπ = 0 ∧ 1 ≤ quotMaxDeg hQ hπ) ∧
        s = (u : A₀) * ps.prod := by
    intro D
    induction D with
    | zero =>
      intro s hs hsp hmax
      have hmax0 : quotMaxDeg hQ hs = 0 := Nat.eq_zero_of_le_zero hmax
      have hs_eq : quotHomogComp hQ 0 s = s := by
        rw [← hmax0]; exact quotHomogComp_self_of_span_zero hQ hs hsp
      have hs_not_m₀ : s ∉ m₀ := by
        rw [mem_quotIrrelevant_iff hQ hd₀, hs_eq]; exact hs
      have hu : IsUnit s := by
        rw [← hs_eq]; exact isUnit_quotHomogComp_zero_of_notMem hQ hd₀ hs_not_m₀
      exact ⟨hu.unit, [], by simp, by simp⟩
    | succ D ih =>
      intro s hs hsp hmax
      by_cases hleD : quotMaxDeg hQ hs ≤ D
      · exact ih s hs hsp hleD
      have hmax_eq : quotMaxDeg hQ hs = D + 1 := by omega
      have hmin_eq : quotMinDeg hQ hs = D + 1 := by
        have := quotMinDeg_le_maxDeg hQ hs; unfold quotDegSpan at hsp; omega
      have hs_in_m₀ : s ∈ m₀ := by
        rw [mem_quotIrrelevant_iff hQ hd₀]
        exact quotHomogComp_eq_zero_of_lt_minDeg hQ hs (by omega)
      have hspan_ne_top : Ideal.span {s} ≠ ⊤ := by
        intro htop
        have h1 : (1 : A₀) ∈ m₀ := (Ideal.span_singleton_le_iff_mem _).mpr hs_in_m₀ (htop.symm ▸ Submodule.mem_top)
        have hm0_ne_top : m₀ ≠ ⊤ := by
          intro hmt
          have h1m : (1 : A₀) ∈ m₀ := hmt.symm ▸ Submodule.mem_top
          rw [mem_quotIrrelevant_iff hQ hd₀] at h1m
          have h10 : quotHomogComp hQ 0 (1 : A₀) = 1 := by
            change Ideal.Quotient.mk (Ideal.span {Q}) (MvPolynomial.homogeneousComponent 0 1) = 1
            rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_one (Fin e) K),
              ite_eq_left rfl]
            rfl
          rw [h10] at h1m
          exact one_ne_zero h1m
        exact hm0_ne_top (Ideal.eq_top_of_isUnit_mem m₀ h1 isUnit_one)
      obtain ⟨P, hP_min, _⟩ := exists_minimalPrime_height_eq (Ideal.span {s}) hspan_ne_top
      have : P.IsPrime := hP_min.1.1
      have hP_ht : P.height = 1 := by
        refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {s}) P hP_min) ?_
        have hP_ne_bot : P ≠ ⊥ := fun hbot => hs (by
          have : s ∈ P := hP_min.1.2 (Ideal.subset_span (Set.mem_singleton s))
          rwa [hbot, Ideal.mem_bot] at this)
        have h0 := Ideal.height_strict_mono_of_isPrime (I := (⊥ : Ideal A₀)) (J := P)
          (bot_lt_iff_ne_bot.mpr hP_ne_bot)
        rw [Ideal.height_bot] at h0
        exact Order.add_one_le_of_lt h0
      -- `P` is homogeneous because `P.comap mkQ` is minimal over the homogeneous ideal `span {Q, s_lift}`
      have hP_hom : IsHomogeneousQuotientIdeal (Ideal.span {Q}) P := by
        obtain ⟨s_raw, hs_raw⟩ := Ideal.Quotient.mk_surjective s
        let s_lift := MvPolynomial.homogeneousComponent (D + 1) s_raw
        have hs_lift_mk : mkQ s_lift = s := by
          have := quotHomogComp_self_of_span_zero hQ hs hsp
          rw [hmax_eq, ← hs_raw, quotHomogComp_mk] at this
          exact this.trans hs_raw
        let I_lift : Ideal (MvPolynomial (Fin e) K) := Ideal.span {Q, s_lift}
        have hI_hom : IsHomogeneousIdeal I_lift := isHomogeneousIdeal_span (by
          intro f hf
          rcases hf with hfQ | hfs
          · rw [hfQ]; exact ⟨d₀, hQ⟩
          · rw [Set.mem_singleton_iff.mp hfs]
            exact ⟨D + 1, MvPolynomial.homogeneousComponent_isHomogeneous (D + 1) s_raw⟩)
        have hP_min_lift : P.comap mkQ ∈ I_lift.minimalPrimes := by
          refine ⟨⟨Ideal.IsPrime.comap _, ?_⟩, fun q hq hqP => ?_⟩
          · rw [Ideal.span_le]
            intro f hf
            rcases hf with hfQ | hfs
            · rw [hfQ]
              change mkQ Q ∈ P
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton Q))]
              exact P.zero_mem
            · rw [Set.mem_singleton_iff.mp hfs]
              change mkQ s_lift ∈ P
              rw [hs_lift_mk]
              exact hP_min.1.2 (Ideal.subset_span (Set.mem_singleton s))
          · have hQ_in_q : Ideal.span {Q} ≤ q := by
              rw [Ideal.span_singleton_le_iff_mem]
              exact hq.2 (Ideal.subset_span (Set.mem_insert Q {s_lift}))
            have : q.IsPrime := hq.1
            have hq_map_prime : (q.map mkQ).IsPrime :=
              Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
                (by rw [Ideal.mk_ker]; exact hQ_in_q)
            have hspan_le_q : Ideal.span {s} ≤ q.map mkQ := by
              rw [Ideal.span_singleton_le_iff_mem, ← hs_lift_mk]
              exact Ideal.mem_map_of_mem mkQ (hq.2 (Ideal.subset_span (Set.mem_insert_of_mem Q (Set.mem_singleton s_lift))))
            have hq_le_P : q.map mkQ ≤ P := by
              rw [Ideal.map_le_iff_le_comap]; exact hqP
            have hP_le_q : P ≤ q.map mkQ := hP_min.2 ⟨hq_map_prime, hspan_le_q⟩ hq_le_P
            intro f hf
            have hf_map : mkQ f ∈ q.map mkQ := hP_le_q hf
            rw [Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective] at hf_map
            obtain ⟨g, hg, hgf⟩ := hf_map
            have hdiff : f - g ∈ Ideal.span {Q} := Ideal.Quotient.eq.mp hgf.symm
            have : f = (f - g) + g := by ring
            rw [this]
            exact q.add_mem (hQ_in_q hdiff) hg
        exact mem_minimalPrimes_isHomogeneous hI_hom hP_min_lift
      obtain ⟨F, dF, hdF_pos, hF_hom, hP_eq⟩ :=
        homog_height_one_prime_isPrincipal_of_loc_ufd hQ hd₀ A_loc P hP_hom hP_ht
      let π : A₀ := mkQ F
      have hπ_ne : π ≠ 0 := by
        intro h0
        have hPbot : P = ⊥ := by
          rw [hP_eq]
          change Ideal.span {π} = ⊥
          rw [h0, Ideal.span_singleton_eq_bot]
        rw [hPbot, Ideal.height_bot] at hP_ht
        exact zero_ne_one hP_ht
      have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ_ne).mp (hP_eq ▸ ‹P.IsPrime›)
      have hπ_comp : quotHomogComp hQ dF π = π := by
        change mkQ (MvPolynomial.homogeneousComponent dF F) = mkQ F
        rw [homogeneousComponent_of_isHomogeneous hF_hom, ite_eq_left rfl]
      have hπ_span : quotDegSpan hQ hπ_ne = 0 ∧ quotMaxDeg hQ hπ_ne = dF := by
        have := quotDegSpan_quotHomogComp_eq_zero hQ (by rwa [hπ_comp] : quotHomogComp hQ dF π ≠ 0)
        simpa [hπ_comp] using this
      have hs_in_P : s ∈ Ideal.span {π} := hP_eq ▸ hP_min.1.2 (Ideal.subset_span (Set.mem_singleton s))
      obtain ⟨t, ht_eq⟩ := Ideal.mem_span_singleton.mp hs_in_P
      have ht_ne : t ≠ 0 := fun ht0 => hs (by rw [ht_eq, ht0, mul_zero])
      have ht_span : quotDegSpan hQ ht_ne = 0 := by
        have hmul := quotDegSpan_mul hQ hπ_ne ht_ne
        have h1 : quotDegSpan hQ (mul_ne_zero hπ_ne ht_ne) = 0 := by
          rw [← hsp]; cases ht_eq; rfl
        omega
      have ht_max : quotMaxDeg hQ ht_ne ≤ D := by
        have hmul := quotMaxDeg_mul hQ hπ_ne ht_ne
        have h1 : quotMaxDeg hQ (mul_ne_zero hπ_ne ht_ne) = D + 1 := by
          rw [← hmax_eq]; cases ht_eq; rfl
        omega
      obtain ⟨u, ps, hps, ht_fac⟩ := ih t ht_ne ht_span ht_max
      refine ⟨u, π :: ps, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hπ_prime, hπ_ne, hπ_span.1, by omega⟩
        · exact hps q hq'
      · rw [ht_eq, ht_fac, List.prod_cons]
        ring
  -- Step 2: Apply `UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one`
  refine UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one fun P hP_prime hP_ht => ?_
  by_cases hhom : ∃ s ∈ P, ∃ (hs : s ≠ 0), quotDegSpan hQ hs = 0
  · -- Case 1: `P` contains a nonzero homogeneous element `s`
    obtain ⟨s, hsP, hs0, hsp⟩ := hhom
    obtain ⟨u, ps, hps, hs_fac⟩ := hfactor (quotMaxDeg hQ hs0) s hs0 hsp le_rfl
    have hprod_in : ps.prod ∈ P := by
      have : (u : A₀) * ps.prod ∈ P := hs_fac ▸ hsP
      have := P.mul_mem_left ((u⁻¹ : A₀ˣ) : A₀) this
      simpa [← mul_assoc] using this
    have hex_pi : ∃ π ∈ ps, π ∈ P := by
      clear hs_fac hsP hsp hs0 s u
      induction ps with
      | nil =>
        exfalso
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hprod_in isUnit_one)
      | cons π rest ih =>
        rw [List.prod_cons] at hprod_in
        rcases hP_prime.mem_or_mem hprod_in with hπ | hrest
        · exact ⟨π, List.mem_cons_self .., hπ⟩
        · obtain ⟨q, hq, hqP⟩ := ih (fun x hx => hps x (List.mem_cons_of_mem π hx)) hrest
          exact ⟨q, List.mem_cons_of_mem π hq, hqP⟩
    obtain ⟨π, hπ_mem, hπ_in_P⟩ := hex_pi
    have hπ_prime : Prime π := (hps π hπ_mem).1
    exact ⟨π, P.eq_span_singleton_of_height_eq_one hP_ht hπ_in_P hπ_prime⟩
  · -- Case 2: `P` contains NO nonzero homogeneous element
    push Not at hhom
    have hP_ne_bot : P ≠ ⊥ := P.ne_bot_of_height_eq_one hP_ht
    obtain ⟨x₀, hx₀P, hx₀_ne⟩ := P.ne_bot_iff.mp hP_ne_bot
    -- Pick `g ∈ P \ {0}` minimizing `quotDegSpan`, and among those minimizing `quotMaxDeg`
    have hex_minSpan : ∃ n : ℕ, ∃ g ∈ P, ∃ hg : g ≠ 0, quotDegSpan hQ hg = n :=
      ⟨quotDegSpan hQ hx₀_ne, x₀, hx₀P, hx₀_ne, rfl⟩
    let minS := Nat.find hex_minSpan
    have hex_minMax : ∃ M : ℕ, ∃ g ∈ P, ∃ hg : g ≠ 0, quotDegSpan hQ hg = minS ∧ quotMaxDeg hQ hg = M := by
      obtain ⟨g, hgP, hg0, hgS⟩ := Nat.find_spec hex_minSpan
      exact ⟨quotMaxDeg hQ hg0, g, hgP, hg0, hgS, rfl⟩
    let minM := Nat.find hex_minMax
    obtain ⟨g, hgP, hg0, hgS, hgM⟩ := Nat.find_spec hex_minMax
    have hg_min_span : ∀ y ∈ P, ∀ (hy : y ≠ 0), minS ≤ quotDegSpan hQ hy := fun y hyP hy0 =>
      Nat.find_min' hex_minSpan ⟨y, hyP, hy0, rfl⟩
    have hg_min_max : ∀ y ∈ P, ∀ (hy : y ≠ 0), quotDegSpan hQ hy = minS → minM ≤ quotMaxDeg hQ hy :=
      fun y hyP hy0 hyS => Nat.find_min' hex_minMax ⟨y, hyP, hy0, hyS, rfl⟩
    -- Claim 1: No homogeneous prime `π` of degree ≥ 1 divides `g`
    have hg_no_hom_dvd : ∀ π : A₀, Prime π → ∀ (hπ : π ≠ 0),
        quotDegSpan hQ hπ = 0 → 1 ≤ quotMaxDeg hQ hπ → ¬ (π ∣ g) := by
      intro π _ hπ0 hπS hπM ⟨g', hg'⟩
      have hπ_not_P : π ∉ P := fun hπP => hhom π hπP hπ0 hπS
      have hg'_P : g' ∈ P := (hP_prime.mem_or_mem (hg' ▸ hgP)).resolve_left hπ_not_P
      have hg'_ne : g' ≠ 0 := fun h0 => hg0 (by rw [hg', h0, mul_zero])
      have hspan_eq : quotDegSpan hQ hg'_ne = minS := by
        have hmul := quotDegSpan_mul hQ hπ0 hg'_ne
        have h1 : quotDegSpan hQ (mul_ne_zero hπ0 hg'_ne) = minS := by
          rw [← hgS]; cases hg'; rfl
        omega
      have hmax_lt : quotMaxDeg hQ hg'_ne < minM := by
        have hmul := quotMaxDeg_mul hQ hπ0 hg'_ne
        have hgM' : quotMaxDeg hQ hg0 = minM := hgM
        have h1 : quotMaxDeg hQ (mul_ne_zero hπ0 hg'_ne) = minM := by
          rw [← hgM']; cases hg'; rfl
        omega
      exact absurd (hg_min_max g' hg'_P hg'_ne hspan_eq) (by omega)
    -- Claim 2: For every `x ∈ P`, `∃ s ≠ 0` homogeneous with `s * x ∈ Ideal.span {g}`
    have hmul_hom : ∀ (S : ℕ) (x : A₀), x ∈ P →
        (∀ hx : x ≠ 0, quotDegSpan hQ hx ≤ S) →
        ∃ (s : A₀) (hs : s ≠ 0), quotDegSpan hQ hs = 0 ∧ s * x ∈ Ideal.span {g} := by
      intro S
      induction S with
      | zero =>
        intro x hxP hxS
        by_cases hx0 : x = 0
        · refine ⟨1, one_ne_zero, ?_, by simp [hx0]⟩
          have h1c : quotHomogComp hQ 0 (1 : A₀) = 1 := by
            change Ideal.Quotient.mk (Ideal.span {Q}) (MvPolynomial.homogeneousComponent 0 1) = 1
            rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_one (Fin e) K),
              ite_eq_left rfl]
            rfl
          have h1ne : quotHomogComp hQ 0 (1 : A₀) ≠ 0 := by rw [h1c]; exact one_ne_zero
          have hsp1 := (quotDegSpan_quotHomogComp_eq_zero hQ h1ne).1
          rw [← hsp1]
          unfold quotDegSpan quotMaxDeg quotMinDeg
          congr 1 <;> simp only [h1c]
        · exfalso
          exact hhom x hxP hx0 (Nat.eq_zero_of_le_zero (hxS hx0))
      | succ S ih =>
        intro x hxP hxS
        by_cases hx0 : x = 0
        · subst hx0; exact ih 0 P.zero_mem (fun h => absurd rfl h)
        by_cases hleS : quotDegSpan hQ hx0 ≤ S
        · exact ih x hxP (fun _ => hleS)
        have hspan_x : quotDegSpan hQ hx0 = S + 1 := by
          have := hxS hx0; omega
        have hminS_le : minS ≤ S + 1 := (hg_min_span x hxP hx0).trans_eq hspan_x
        let m := quotMaxDeg hQ hg0
        let d := quotMaxDeg hQ hx0
        let g_top := quotHomogComp hQ m g
        let x_top := quotHomogComp hQ d x
        have hg_top_ne : g_top ≠ 0 := quotHomogComp_maxDeg_ne_zero hQ hg0
        have hx_top_ne : x_top ≠ 0 := quotHomogComp_maxDeg_ne_zero hQ hx0
        let y := g_top * x - x_top * g
        have hyP : y ∈ P := P.sub_mem (P.mul_mem_left g_top hxP) (P.mul_mem_left x_top hgP)
        have hy_span_le : ∀ hy0 : y ≠ 0, quotDegSpan hQ hy0 ≤ S := by
          intro hy0
          -- Show `quotMaxDeg hQ hy0 < m + d` and `m + quotMinDeg hQ hx0 ≤ quotMinDeg hQ hy0`
          have htop_zero : ∀ n ≥ m + d, quotHomogComp hQ n y = 0 := by
            intro n hn
            have hgx : quotHomogComp hQ n (g_top * x) =
                if n = m + d then g_top * x_top else 0 := by
              rw [quotHomogComp_mul]
              by_cases hnd : n = m + d
              · subst hnd
                rw [ite_eq_left rfl, Finset.sum_eq_single (m, d)]
                · congr 1
                  have h1 := quotHomogComp_self_of_span_zero hQ hg_top_ne
                    (quotDegSpan_quotHomogComp_eq_zero hQ hg_top_ne).1
                  rwa [(quotDegSpan_quotHomogComp_eq_zero hQ hg_top_ne).2] at h1
                · intro k hk hne
                  have hsum : k.1 + k.2 = m + d := Finset.mem_antidiagonal.mp hk
                  by_cases hkm : k.1 = m
                  · exfalso; exact hne (Prod.ext hkm (by omega))
                  · have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hg_top_ne
                    have hmn : quotMinDeg hQ hg_top_ne = m := by
                      have := quotMinDeg_le_maxDeg hQ hg_top_ne; unfold quotDegSpan at hsp; omega
                    by_cases hlt : k.1 < m
                    · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hg_top_ne (by omega), zero_mul]
                    · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hg_top_ne (by omega), zero_mul]
                · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (m, d)).mpr rfl) hnot
              · rw [ite_eq_right (fun h => absurd h hnd)]
                refine Finset.sum_eq_zero fun k hk => ?_
                have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
                by_cases hkm : k.1 = m
                · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hx0 (by omega), mul_zero]
                · have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hg_top_ne
                  have hmn : quotMinDeg hQ hg_top_ne = m := by
                    have := quotMinDeg_le_maxDeg hQ hg_top_ne; unfold quotDegSpan at hsp; omega
                  by_cases hlt : k.1 < m
                  · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hg_top_ne (by omega), zero_mul]
                  · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hg_top_ne (by omega), zero_mul]
            have hxg : quotHomogComp hQ n (x_top * g) =
                if n = m + d then x_top * g_top else 0 := by
              rw [quotHomogComp_mul]
              by_cases hnd : n = m + d
              · subst hnd
                rw [ite_eq_left rfl, Finset.sum_eq_single (d, m)]
                · congr 1
                  have h1 := quotHomogComp_self_of_span_zero hQ hx_top_ne
                    (quotDegSpan_quotHomogComp_eq_zero hQ hx_top_ne).1
                  rwa [(quotDegSpan_quotHomogComp_eq_zero hQ hx_top_ne).2] at h1
                · intro k hk hne
                  have hsum : k.1 + k.2 = m + d := Finset.mem_antidiagonal.mp hk
                  by_cases hkd : k.1 = d
                  · exfalso; exact hne (Prod.ext hkd (by omega))
                  · have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hx_top_ne
                    have hmn : quotMinDeg hQ hx_top_ne = d := by
                      have := quotMinDeg_le_maxDeg hQ hx_top_ne; unfold quotDegSpan at hsp; omega
                    by_cases hlt : k.1 < d
                    · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hx_top_ne (by omega), zero_mul]
                    · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hx_top_ne (by omega), zero_mul]
                · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (d, m)).mpr (add_comm d m)) hnot
              · rw [ite_eq_right (fun h => absurd h hnd)]
                refine Finset.sum_eq_zero fun k hk => ?_
                have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
                by_cases hkd : k.1 = d
                · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hg0 (by omega), mul_zero]
                · have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hx_top_ne
                  have hmn : quotMinDeg hQ hx_top_ne = d := by
                    have := quotMinDeg_le_maxDeg hQ hx_top_ne; unfold quotDegSpan at hsp; omega
                  by_cases hlt : k.1 < d
                  · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hx_top_ne (by omega), zero_mul]
                  · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hx_top_ne (by omega), zero_mul]
            rw [map_sub, hgx, hxg]
            split_ifs <;> ring
          have hbot_zero : ∀ n < m + quotMinDeg hQ hx0, quotHomogComp hQ n y = 0 := by
            intro n hn
            have hgx0 : quotHomogComp hQ n (g_top * x) = 0 := by
              rw [quotHomogComp_mul]
              refine Finset.sum_eq_zero fun k hk => ?_
              have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
              by_cases hkm : k.1 = m
              · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hx0 (by omega), mul_zero]
              · have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hg_top_ne
                have hmn : quotMinDeg hQ hg_top_ne = m := by
                  have := quotMinDeg_le_maxDeg hQ hg_top_ne; unfold quotDegSpan at hsp; omega
                by_cases hlt : k.1 < m
                · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hg_top_ne (by omega), zero_mul]
                · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hg_top_ne (by omega), zero_mul]
            have hxg0 : quotHomogComp hQ n (x_top * g) = 0 := by
              rw [quotHomogComp_mul]
              refine Finset.sum_eq_zero fun k hk => ?_
              have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
              have hle_min : m + quotMinDeg hQ hx0 ≤ d + quotMinDeg hQ hg0 := by
                have h1 := quotMinDeg_le_maxDeg hQ hg0
                have h2 := quotMinDeg_le_maxDeg hQ hx0
                unfold quotDegSpan at hgS hspan_x
                omega
              by_cases hkd : k.1 = d
              · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hg0 (by omega), mul_zero]
              · have ⟨hsp, hmx⟩ := quotDegSpan_quotHomogComp_eq_zero hQ hx_top_ne
                have hmn : quotMinDeg hQ hx_top_ne = d := by
                  have := quotMinDeg_le_maxDeg hQ hx_top_ne; unfold quotDegSpan at hsp; omega
                by_cases hlt : k.1 < d
                · rw [quotHomogComp_eq_zero_of_lt_minDeg hQ hx_top_ne (by omega), zero_mul]
                · rw [quotHomogComp_eq_zero_of_gt_maxDeg hQ hx_top_ne (by omega), zero_mul]
            rw [map_sub, hgx0, hxg0, sub_zero]
          have hmax_y : quotMaxDeg hQ hy0 < m + d := by
            by_contra hge
            exact quotHomogComp_maxDeg_ne_zero hQ hy0 (htop_zero _ (by omega))
          have hmin_y : m + quotMinDeg hQ hx0 ≤ quotMinDeg hQ hy0 := by
            by_contra hlt
            exact quotHomogComp_minDeg_ne_zero hQ hy0 (hbot_zero _ (by omega))
          unfold quotDegSpan at hspan_x ⊢
          omega
        obtain ⟨s, hs0, hsS, hsy⟩ := ih y hyP hy_span_le
        refine ⟨s * g_top, mul_ne_zero hs0 hg_top_ne, ?_, ?_⟩
        · rw [quotDegSpan_mul hQ hs0 hg_top_ne, hsS,
            (quotDegSpan_quotHomogComp_eq_zero hQ hg_top_ne).1]
        · have heq : (s * g_top) * x = s * y + (s * x_top) * g := by simp only [y]; ring
          rw [heq]
          exact Ideal.add_mem _ hsy (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton g)))
    -- Claim 3: `P = Ideal.span {g}`
    refine ⟨g, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hgP)⟩
    intro x hxP
    by_cases hx0 : x = 0
    · rw [hx0]; exact Ideal.zero_mem _
    obtain ⟨s, hs0, hsS, hsx⟩ := hmul_hom (quotDegSpan hQ hx0) x hxP (fun _ => le_rfl)
    obtain ⟨u, ps, hps, hs_fac⟩ := hfactor (quotMaxDeg hQ hs0) s hs0 hsS le_rfl
    have hprod_dvd : g ∣ ps.prod * x := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hsx
      refine ⟨((u⁻¹ : A₀ˣ) : A₀) * a, ?_⟩
      calc
        ps.prod * x = ((u⁻¹ : A₀ˣ) : A₀) * ((u : A₀) * ps.prod * x) := by
          rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : A₀ˣ) : A₀) * (s * x) := by rw [← hs_fac]
        _ = ((u⁻¹ : A₀ˣ) : A₀) * (g * a) := by rw [ha]
        _ = g * (((u⁻¹ : A₀ˣ) : A₀) * a) := by ring
    have hg_dvd_x : g ∣ x := by
      clear hs_fac hsx hsS hs0 s u hx0 hxP
      induction ps with
      | nil => simpa using hprod_dvd
      | cons π rest ih =>
        rw [List.prod_cons, mul_assoc] at hprod_dvd
        obtain ⟨hπ_prime, hπ0, hπS, hπM⟩ := hps π (List.mem_cons_self ..)
        obtain ⟨a, ha⟩ := hprod_dvd
        have hπ_dvd_ga : π ∣ g * a := ⟨rest.prod * x, ha.symm⟩
        have hπ_dvd_a : π ∣ a := (hπ_prime.dvd_or_dvd hπ_dvd_ga).resolve_left
          (hg_no_hom_dvd π hπ_prime hπ0 hπS hπM)
        obtain ⟨b, rfl⟩ := hπ_dvd_a
        have hcancel : rest.prod * x = g * b :=
          mul_left_cancel₀ hπ0 (by rw [ha]; ring)
        exact ih (fun q hq => hps q (List.mem_cons_of_mem π hq)) ⟨b, hcancel⟩
    exact Ideal.mem_span_singleton.mpr hg_dvd_x

/-- Abstract complete-intersection helper: over any field `K`, if `Q` is irreducible homogeneous
of degree `d_0 ≥ 1` and `A_{0, 𝔪_0}` is a UFD, then every homogeneous height-2 prime `Q_2`
containing `Q` equals `Ideal.span {Q, G}` for some homogeneous `G` of positive degree. -/
theorem codim2_ci_of_loc_irrelevant_ufd
    (hQ : Q.IsHomogeneous d₀) (hd₀ : 1 ≤ d₀) (hQ_irred : Irreducible Q)
    [IsDomain (MvPolynomial (Fin e) K ⧸ Ideal.span {Q})]
    [((irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q}))).IsPrime]
    (A_loc : Type*) [CommRing A_loc] [IsDomain A_loc]
    [Algebra (MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) A_loc]
    [IsLocalization.AtPrime A_loc ((irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q})))]
    [UniqueFactorizationMonoid A_loc]
    (Q₂ : Ideal (MvPolynomial (Fin e) K)) [Q₂.IsPrime]
    (hQ₂_hom : IsHomogeneousIdeal Q₂) (hQ_in : Q ∈ Q₂) (hQ₂_ht : Q₂.height = 2) :
    ∃ (G : MvPolynomial (Fin e) K) (dG : ℕ),
      0 < dG ∧ G.IsHomogeneous dG ∧ Q₂ = Ideal.span {Q, G} := by
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irred
  have : (Ideal.span {Q}).IsPrime := (Ideal.span_singleton_prime hQ_prime.ne_zero).mpr hQ_prime
  let mkQ := Ideal.Quotient.mk (Ideal.span {Q})
  let P_bar : Ideal (MvPolynomial (Fin e) K ⧸ Ideal.span {Q}) := Q₂.map mkQ
  have hQ_le : Ideal.span {Q} ≤ Q₂ := (Ideal.span_singleton_le_iff_mem _).mpr hQ_in
  have : P_bar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hQ_le)
  have hP_comap : P_bar.comap mkQ = Q₂ := by
    rw [Ideal.comap_map_of_surjective mkQ Ideal.Quotient.mk_surjective,
      show Ideal.comap mkQ ⊥ = Ideal.span {Q} from Ideal.mk_ker,
      sup_eq_left.mpr hQ_le]
  have hP_hom : IsHomogeneousQuotientIdeal (Ideal.span {Q}) P_bar := by
    unfold IsHomogeneousQuotientIdeal; rwa [hP_comap]
  have hcat := mvPolynomial_prime_height_add_height_quotient K e (Ideal.span {Q}) Q₂ hQ_le
  have hspanQ_ht : (Ideal.span {Q}).height = 1 := by
    refine le_antisymm ?_ ?_
    · have hne : Ideal.span {Q} ≠ ⊤ := by
        rw [ne_eq, Ideal.span_singleton_eq_top]; exact hQ_irred.not_isUnit
      simpa using Ideal.height_span_le_card_of_span_ne_top (s := ({Q} : Finset (MvPolynomial (Fin e) K)))
        (by simpa using hne)
    · have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin e) K)) < Ideal.span {Q} := by
        rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hQ_irred.ne_zero
      have h0 := Ideal.height_strict_mono_of_isPrime (I := (⊥ : Ideal (MvPolynomial (Fin e) K)))
        (J := Ideal.span {Q}) hbot_lt
      rw [Ideal.height_bot] at h0
      exact Order.add_one_le_of_lt h0
  rw [hspanQ_ht, hQ₂_ht] at hcat
  have hP_ht : P_bar.height = 1 := by
    cases h : P_bar.height with
    | top => rw [h] at hcat; simp at hcat
    | coe n =>
      rw [h] at hcat
      norm_cast at hcat ⊢
      omega
  obtain ⟨G, dG, hdG_pos, hG_hom, hP_gen⟩ :=
    homog_height_one_prime_isPrincipal_of_loc_ufd hQ hd₀ A_loc P_bar hP_hom hP_ht
  refine ⟨G, dG, hdG_pos, hG_hom, ?_⟩
  refine le_antisymm ?_ ?_
  · intro f hf
    have hfm : mkQ f ∈ Ideal.span {mkQ G} := hP_gen ▸ Ideal.mem_map_of_mem mkQ hf
    obtain ⟨a_bar, ha_bar⟩ := Ideal.mem_span_singleton.mp hfm
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a_bar
    have hdiff : f - G * a ∈ Ideal.span {Q} := Ideal.Quotient.eq.mp (by rw [map_mul]; exact ha_bar)
    have : f = (f - G * a) + a * G := by ring
    rw [this]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem Q (Set.mem_singleton G))))
    exact Ideal.span_mono (by intro x hx; exact Set.mem_insert_iff.mpr (Or.inl hx)) hdiff
  · rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · exact hQ_in
    · rw [← hP_comap, SetLike.mem_coe, Ideal.mem_comap, hP_gen]
      exact Ideal.subset_span (Set.mem_singleton _)

end GradedUFD

/-- **Theorem 9.1(b)(ii) (Universal graded UFD and codimension-2 complete intersection):**
Assuming `r - c - s ≥ 5` and Grothendieck's parafactoriality theorem
(`[SGA2, Exp. XI, Cor. 3.14]`: `UniqueFactorizationMonoid (Localization.AtPrime 𝔪_0)`),
1. `A_0 = R_0 ⧸ (Q_y|_V)` is a unique factorization domain, and
2. Every homogeneous height-2 prime `Q_2 ⊂ R_0` containing `Q_y|_V` is a complete intersection
   `Q_2 = (Q_y|_V, F)` for a homogeneous polynomial `F ∈ R_0` of positive degree. -/
theorem univ_fact_graded_ufd_and_ci {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (hr : 5 ≤ r - p_Z.height.toNat - s) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    let Q := universalPolyQ p N h e p_Z V b F
    let A₀ := universalHypersurfaceRing p N h e p_Z V b F
    let m₀ : @Ideal A₀ CommRing.toCommSemiring.toSemiring :=
      (irrelevantIdeal K e).map (Ideal.Quotient.mk (Ideal.span {Q}))
    m₀.IsPrime ∧
      ∀ [m₀.IsPrime] (A_loc : Type*) [CommRing A_loc] [IsDomain A_loc] [Algebra A₀ A_loc]
        [IsLocalization.AtPrime A_loc m₀] [UniqueFactorizationMonoid A_loc],
        UniqueFactorizationMonoid A₀ ∧
          ∀ (Q₂ : Ideal (MvPolynomial (Fin e) K)) [Q₂.IsPrime],
            IsHomogeneousIdeal Q₂ → Q ∈ Q₂ → Q₂.height = 2 →
            ∃ (G : MvPolynomial (Fin e) K) (dG : ℕ),
              0 < dG ∧ G.IsHomogeneous dG ∧ Q₂ = Ideal.span {Q, G} := by
  intro K Q A₀ m₀
  have hQ_hom : Q.IsHomogeneous d₀ := universalPolyQ_isHomogeneous p N h e d₀ p_Z V b F hF_hom
  have hQ_irred : Irreducible Q :=
    univ_fact_Q_irreducible p N h e s r d₀ hd₀ hes p_Z V b F hF_hom hF_ht (by omega)
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irred
  have : (Ideal.span {Q}).IsPrime := (Ideal.span_singleton_prime hQ_prime.ne_zero).mpr hQ_prime
  have : IsDomain A₀ := Ideal.Quotient.isDomain (Ideal.span {Q})
  have hm₀ : m₀.IsPrime := isPrime_quotIrrelevant hQ_hom hd₀
  refine ⟨hm₀, fun A_loc _ _ _ _ _ => ?_⟩
  exact ⟨ufd_of_loc_irrelevant_ufd hQ_hom hd₀ A_loc,
    fun Q₂ _ hQ₂_hom hQ_in hQ₂_ht =>
      codim2_ci_of_loc_irrelevant_ufd hQ_hom hd₀ hQ_irred A_loc Q₂ hQ₂_hom hQ_in hQ₂_ht⟩

/-- **Theorem 9.1(b)(iii) (Non-reducedness / multiplicity `> 1` of `{P_y|_V = 0}` along any prime of
height `< r - c - s`):**
For any prime `P ⊂ K[ξ_1,…,ξ_e]` containing `P_y|_V` with `P.height < r - c - s`, letting
`φ = MvPolynomial.map (frobenius K p)` and `Q₂ = (P.map φ).radical`, we have:
1. `Q₂` is prime with `Q₂.comap φ = P`, `Q₂.height = P.height`, and `Q_y|_V ∈ Q₂`, and
2. `(P.map φ).map (algebraMap R_0 R_{0, Q₂}) < maximalIdeal R_{0, Q₂}` (strict inequality, so the
   Frobenius base-change length `ℓ > 1` at `Q₂`). -/
theorem univ_fact_codim_lt_nonreduced {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (P : Ideal (MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))) [P.IsPrime]
    (hP_mem : universalPolyP p N h e p_Z V b F ∈ P)
    (hP_ht : P.height < ((r - p_Z.height.toNat - s : ℕ) : ℕ∞)) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let φ : MvPolynomial (Fin e) K →+* MvPolynomial (Fin e) K := MvPolynomial.map (frobenius K p)
    let Q₂ := (P.map φ).radical
    Q₂.IsPrime ∧ Q₂.comap φ = P ∧ Q₂.height = P.height ∧
      universalPolyQ p N h e p_Z V b F ∈ Q₂ ∧
      ∀ (_ : Q₂.IsPrime),
        (P.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂)) <
          IsLocalRing.maximalIdeal (Localization.AtPrime Q₂) := by
  intro K
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let φ : MvPolynomial (Fin e) K →+* MvPolynomial (Fin e) K := MvPolynomial.map (frobenius K p)
  let Q₂ := (P.map φ).radical
  let Q := universalPolyQ p N h e p_Z V b F
  have : CharP (MvPolynomial (Fin e) K) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin e) K) p
  -- Every `f^p` lies in `range φ`!
  have hpow_range : ∀ f : MvPolynomial (Fin e) K, ∃ u : MvPolynomial (Fin e) K, φ u = f ^ p := by
    intro f
    refine ⟨∑ m ∈ f.support, MvPolynomial.monomial (p • m) (f.coeff m), ?_⟩
    conv_rhs => rw [f.as_sum]
    rw [map_sum, sum_pow_char]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.monomial_pow, frobenius_def]
  have hpow_range_iter : ∀ (n : ℕ) (f : MvPolynomial (Fin e) K), 1 ≤ n →
      ∃ u : MvPolynomial (Fin e) K, φ u = f ^ (p ^ n) := by
    intro n f hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ, pow_mul]
    exact hpow_range (f ^ (p ^ n'))
  have hcomap_eq : (P.map φ).comap φ = P :=
    ideal_comap_map_mvPolynomial_of_fieldHom (frobenius K p) P
  -- `Q₂` is prime
  have hQ₂_prime : Q₂.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin e) K) ∈ Q₂ := htop.symm ▸ Submodule.mem_top
      obtain ⟨n, hn⟩ := h1
      rw [one_pow] at hn
      have h1P : (1 : MvPolynomial (Fin e) K) ∈ P := by
        rw [← hcomap_eq, Ideal.mem_comap, map_one]; exact hn
      exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
    · intro a b hab
      obtain ⟨n, hn⟩ := hab
      have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hle_pow : n ≤ p ^ (n + 1) := by
        have : n < 2 ^ (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_pow_self (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
        exact le_trans (le_of_lt this) (Nat.pow_le_pow_left hp_ge2 (n + 1))
      have hpow_mem : (a * b) ^ (p ^ (n + 1)) ∈ P.map φ := by
        have hsub : p ^ (n + 1) = n + (p ^ (n + 1) - n) := by omega
        rw [hsub, pow_add]
        exact Ideal.mul_mem_right _ _ hn
      obtain ⟨ua, hua⟩ := hpow_range_iter (n + 1) a (by omega)
      obtain ⟨ub, hub⟩ := hpow_range_iter (n + 1) b (by omega)
      have hmul_in : ua * ub ∈ P := by
        rw [← hcomap_eq, Ideal.mem_comap, map_mul, hua, hub, ← mul_pow]
        exact hpow_mem
      rcases Ideal.IsPrime.mem_or_mem inferInstance hmul_in with haP | hbP
      · left; exact ⟨p ^ (n + 1), hua ▸ Ideal.mem_map_of_mem φ haP⟩
      · right; exact ⟨p ^ (n + 1), hub ▸ Ideal.mem_map_of_mem φ hbP⟩
  have hQ₂_comap : Q₂.comap φ = P := by
    refine le_antisymm ?_ (Ideal.le_comap_of_map_le Ideal.le_radical)
    intro f hf
    obtain ⟨n, hn⟩ := hf
    have : f ^ n ∈ P := by
      rw [← hcomap_eq, Ideal.mem_comap, map_pow]; exact hn
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance n this
  -- `Q₂` is the unique prime over `P` and `Q₂.height = P.height`
  have hQ₂_ht : Q₂.height = P.height := by
    -- `P.height ≤ Q₂.height` from `ideal_height_le_map_fieldHom` (Going-Down via `φ`),
    -- and `Q₂.height ≤ P.height` since every strict chain below `Q₂` contracts to a strict chain below `P`!
    have hle1 : P.height ≤ Q₂.height :=
      (ideal_height_le_map_fieldHom (frobenius K p) P).trans (Ideal.height_mono Ideal.le_radical)
    have hle2 : Q₂.height ≤ P.height := by
      rw [PrimeSpectrum.height_eq_orderHeight ⟨Q₂, hQ₂_prime⟩,
        PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩,
        Order.height_eq_iSup_last_eq, Order.height_eq_iSup_last_eq]
      refine iSup_le fun s => iSup_le fun hs => ?_
      let s' : LTSeries (PrimeSpectrum (MvPolynomial (Fin e) K)) :=
        { length := s.length
          toFun := fun i => ⟨(s i).asIdeal.comap φ, Ideal.IsPrime.comap φ⟩
          step := fun i => by
            have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
            change (s i.castSucc).asIdeal.comap φ < (s i.succ).asIdeal.comap φ
            refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne (le_antisymm hlt.le ?_)
            intro f hf
            obtain ⟨u, hu⟩ := hpow_range f
            have hu_in : u ∈ (s i.succ).asIdeal.comap φ := by
              rw [Ideal.mem_comap, hu]
              exact Ideal.pow_mem_of_mem _ hf p (Fact.out : p.Prime).pos
            rw [← heq] at hu_in
            have hfp : f ^ p ∈ (s i.castSucc).asIdeal := hu ▸ hu_in
            exact (s i.castSucc).isPrime.mem_of_pow_mem p hfp }
      have hs'_last : s'.last = ⟨P, inferInstance⟩ := by
        ext x
        change x ∈ (s.last).asIdeal.comap φ ↔ x ∈ P
        rw [hs, hQ₂_comap]
      exact le_iSup_of_le s' (le_iSup_of_le hs'_last le_rfl)
    exact le_antisymm hle2 hle1
  have hQ_in_Q₂ : Q ∈ Q₂ := by
    refine ⟨p, ?_⟩
    rw [← mvPolynomial_map_frobenius_universalPolyP p N h e p_Z V b F]
    exact Ideal.mem_map_of_mem φ hP_mem
  refine ⟨hQ₂_prime, hQ₂_comap, hQ₂_ht, hQ_in_Q₂, fun _ => ?_⟩
  let R₀ := MvPolynomial (Fin e) K
  let R_loc := Localization.AtPrime Q₂
  have hle_max : (P.map φ).map (algebraMap R₀ R_loc) ≤ IsLocalRing.maximalIdeal R_loc := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q₂ R_loc]
    exact Ideal.map_mono Ideal.le_radical
  refine lt_of_le_of_ne hle_max fun heq => ?_
  -- If equal, then `algebraMap Q ∈ (P.map φ) R_loc`, so `s * Q ∈ P.map φ` for some `s ∉ Q₂`
  have hQ_loc : algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂) Q ∈
      (P.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂)) := by
    rw [heq, ← IsLocalization.AtPrime.map_eq_maximalIdeal Q₂ (Localization.AtPrime Q₂)]
    exact Ideal.mem_map_of_mem _ hQ_in_Q₂
  have hQ_loc' := (IsLocalization.mem_map_algebraMap_iff Q₂.primeCompl (Localization.AtPrime Q₂)).mp hQ_loc
  obtain ⟨⟨⟨f, hf⟩, s_sub⟩, hsf⟩ := hQ_loc'
  have hsQ_eq : (s_sub : MvPolynomial (Fin e) K) * Q = f := by
    have hinj := IsLocalization.injective (Localization.AtPrime Q₂) Q₂.primeCompl_le_nonZeroDivisors
    apply hinj
    simpa [map_mul, Algebra.smul_def, mul_comm] using hsf
  have hsQ_mem : (s_sub : R₀) * Q ∈ P.map φ := hsQ_eq ▸ hf
  -- Apply every derivation `D_j` from `exists_derivations_universalPolyQ_height`
  obtain ⟨D, hD_ht⟩ := exists_derivations_universalPolyQ_height p N h e s r d₀ hd₀ hes p_Z V b F
    hF_hom hF_ht
  let m : ℕ := N - p_Z.height.toNat
  let H : Fin m → R₀ := fun j => mvPolynomialCoeffDerivation (D j) Q
  have hH_le : Ideal.span (Set.range H) ≤ Q₂ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    -- `mvPolynomialCoeffDerivation (D j)` sends `P.map φ` into `P.map φ`!
    have hD_map : ∀ g ∈ P.map φ, mvPolynomialCoeffDerivation (D j) g ∈ P.map φ := by
      intro g hg
      rw [Ideal.map] at hg
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        rw [map_add]; exact Ideal.add_mem _ ha hb) (fun a b hb_mem hb => ?_) hg
      · rintro _ ⟨u, _, rfl⟩
        rw [mvPolynomialCoeffDerivation_map_frobenius p (D j) u]
        exact Ideal.zero_mem _
      · change mvPolynomialCoeffDerivation (D j) (a * b) ∈ P.map φ
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ hb_mem)
    have hDsQ : mvPolynomialCoeffDerivation (D j) ((s_sub : R₀) * Q) ∈ Q₂ :=
      Ideal.le_radical (hD_map ((s_sub : R₀) * Q) hsQ_mem)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hDsQ
    have h2 : Q * mvPolynomialCoeffDerivation (D j) (s_sub : R₀) ∈ Q₂ := Q₂.mul_mem_right _ hQ_in_Q₂
    have h1 : (s_sub : R₀) * H j ∈ Q₂ := by
      have : (s_sub : R₀) * H j = ((s_sub : R₀) * H j + Q * mvPolynomialCoeffDerivation (D j) (s_sub : R₀)) -
          Q * mvPolynomialCoeffDerivation (D j) (s_sub : R₀) := by ring
      rw [this]
      exact Q₂.sub_mem hDsQ h2
    exact (hQ₂_prime.mem_or_mem h1).resolve_left s_sub.2
  have hcontra : ((r - p_Z.height.toNat - s : ℕ) : ℕ∞) ≤ Q₂.height :=
    hD_ht.trans (Ideal.height_mono hH_le)
  rw [hQ₂_ht] at hcontra
  exact absurd (hcontra.trans_lt hP_ht) (lt_irrefl _)

end Theorem9_1b

/-! ## Section 6: Concrete Non-Vacuous Compiled Witness for Theorem 9.1(a) & 9.1(b)(i) -/

section ConcreteWitness

/-- Non-vacuous witness instantiating Theorem 9.1(a) and 9.1(b)(i) with `p = 3`,
`k = AlgebraicClosure (ZMod 3)`, `N = h = e = 5`, `s = c = 0`, `d_0 = 2`, `r = 5`,
`F_i = u_i^2`, and `p_Z = ⊥` (`r - c - s = 5`). -/
theorem univ_fact_witness :
    let k := AlgebraicClosure (ZMod 3)
    let p_Z : Ideal (MvPolynomial (Fin 5) k) := ⊥
    let K := FractionRing (MvPolynomial (Fin 5) k ⧸ p_Z)
    let V : Submodule K (Fin 5 → K) := ⊤
    let b : Module.Basis (Fin 5) K V :=
      (Pi.basisFun K (Fin 5)).map (Submodule.topEquiv.symm)
    let F : Fin 5 → MvPolynomial (Fin 5) k := fun i => MvPolynomial.X i ^ 2
    Irreducible (universalPolyQ 3 5 5 5 p_Z V b F) ∧
      Irreducible (universalPolyP 3 5 5 5 p_Z V b F) ∧
      (universalPolyP 3 5 5 5 p_Z V b F).totalDegree = 6 ∧
      IsDomain (universalHypersurfaceRing 3 5 5 5 p_Z V b F) ∧
      ∀ (q : @Ideal (universalHypersurfaceRing 3 5 5 5 p_Z V b F) CommRing.toCommSemiring.toSemiring)
        [q.IsPrime],
        q.height ≤ 3 → IsRegularLocalRing (Localization.AtPrime q) := by
  intro k p_Z K V b F
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : CharP k 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k).injective 3
  have : PerfectField k :=
    { separable_of_irreducible := fun {f} hf => by
        have hdeg : f.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible k hf
        have hnat : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
        have hderiv_ne : f.derivative ≠ 0 := by
          intro h0
          have hcoeff : f.coeff 1 = 0 := by
            have := congrArg (fun g : Polynomial k => g.coeff 0) h0
            simpa [Polynomial.coeff_derivative] using this
          have hlc : f.leadingCoeff = 0 := by rwa [Polynomial.leadingCoeff, hnat]
          exact hf.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hlc)
        have hderiv_deg : f.derivative.natDegree = 0 := by
          have := Polynomial.natDegree_derivative_le f
          omega
        have hderiv_eq : f.derivative = Polynomial.C (f.derivative.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hderiv_deg
        have hc0 : f.derivative.coeff 0 ≠ 0 := fun h => hderiv_ne (by rw [hderiv_eq, h, map_zero])
        have hu : IsUnit f.derivative := by
          rw [hderiv_eq]; exact (IsUnit.mk0 _ hc0).map Polynomial.C
        exact ⟨0, ((hu.unit⁻¹ : (Polynomial k)ˣ) : Polynomial k), by
          rw [zero_mul, zero_add, hu.val_inv_mul]⟩ }
  have hF_hom : ∀ i : Fin 5, (F i).IsHomogeneous 2 := fun i => by
    simpa [F] using (MvPolynomial.isHomogeneous_X k i).pow 2
  have hirr_max : (irrelevantIdeal k 5).IsMaximal := by
    have hker : RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 5)) = irrelevantIdeal k 5 := by
      ext f; exact (mem_irrelevantIdeal_iff f).symm
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)
  have hF_ht : (5 : ℕ∞) ≤ (Ideal.span (Set.range F)).height := by
    have hrad : (Ideal.span (Set.range F)).radical = irrelevantIdeal k 5 := by
      refine le_antisymm ?_ ?_
      · rw [hirr_max.isPrime.radical_le_iff, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.pow_mem_of_mem (irrelevantIdeal k 5)
          (Ideal.subset_span (Set.mem_range_self i)) 2 (by decide)
      · rw [irrelevantIdeal, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨2, Ideal.subset_span (Set.mem_range_self i)⟩
    have hht_eq : (Ideal.span (Set.range F)).height = (irrelevantIdeal k 5).height := by
      have hmin : (Ideal.span (Set.range F)).minimalPrimes = {irrelevantIdeal k 5} := by
        ext q
        simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hq_prime, hle⟩, _⟩
          have hirr_le_q : irrelevantIdeal k 5 ≤ q := by
            rw [← hrad]
            exact hq_prime.radical_le_iff.mpr hle
          exact (hirr_max.eq_of_le hq_prime.ne_top hirr_le_q).symm
        · rintro rfl
          refine ⟨⟨hirr_max.isPrime, ?_⟩, fun q ⟨hq_prime, hle⟩ _ => ?_⟩
          · rw [← hrad]; exact Ideal.le_radical
          · rw [← hrad]; exact hq_prime.radical_le_iff.mpr hle
      rw [Ideal.height_eq_inf_minimalPrimes, hmin, iInf_singleton]
    rw [hht_eq, mvPolynomial_maximal_height k 5 (irrelevantIdeal k 5)]
    exact le_rfl
  have hpZ_ht : p_Z.height.toNat = 0 := by
    change (⊥ : Ideal (MvPolynomial (Fin 5) k)).height.toNat = 0
    rw [Ideal.height_bot]; rfl
  have hr3 : 3 ≤ 5 - p_Z.height.toNat - 0 := by omega
  have hr5 : 5 ≤ 5 - p_Z.height.toNat - 0 := by omega
  have hQ := univ_fact_Q_irreducible 3 5 5 5 0 5 2 (by omega) rfl p_Z V b F hF_hom hF_ht hr3
  have hP := univ_fact_P_irreducible 3 5 5 5 0 5 2 (by omega) rfl p_Z V b F hF_hom hF_ht hr3
  have hReg := univ_fact_regular_codim 3 5 5 5 0 5 2 (by omega) rfl p_Z V b F hF_hom hF_ht hr5
  refine ⟨hQ, hP.1, hP.2, hReg.1, fun q hq hq3 => hReg.2 q (by simpa [hpZ_ht] using hq3)⟩

end ConcreteWitness

end CarlssonChow
