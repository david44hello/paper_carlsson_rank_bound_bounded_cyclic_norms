-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonChow.Defs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open MvPolynomial Ideal

namespace CarlssonChow

/-! # Elementary Proof of Serre's Height Formula (Theorem 14.1(b))

Proves Theorem 14.1(b) of the accompanying paper directly from Lean's three standard axioms:
for any proper homogeneous `𝒜_p`-invariant ideal `I ⊂ 𝔽_p[t_1, …, t_h]`,
`ht(I) = h - max { dim_{𝔽_p}(L) : L ⊆ 𝔽_p^h linear, f|_{L ⊗ 𝔽̄_p} ≡ 0 ∀ f ∈ I }`.
-/

section LinearIdeals

variable {K : Type*} [Field K]

/-- Coordinatewise zero-tail subspace `{ v : Fin h → K | ∀ i, d ≤ i.val → v i = 0 }`. -/
def coordSubspace (K : Type*) [Field K] (h d : ℕ) : Submodule K (Fin h → K) where
  carrier := { v | ∀ i : Fin h, d ≤ i.val → v i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- The coordinate ideal `(X_d, …, X_{h-1}) ⊆ K[X_0, …, X_{h-1}]`. -/
def coordIdeal (K : Type*) [Field K] (h d : ℕ) : Ideal (MvPolynomial (Fin h) K) :=
  Ideal.span ((fun i : { i : Fin h // d ≤ i.val } => (X i.val : MvPolynomial (Fin h) K)) '' Set.univ)

/-- Projection `K[X_0, …, X_{h-1}] → K[X_0, …, X_{d-1}]` killing `X_i` for `i ≥ d`. -/
def coordProj (K : Type*) [Field K] (h d : ℕ) :
    MvPolynomial (Fin h) K →ₐ[K] MvPolynomial { i : Fin h // i.val < d } K :=
  MvPolynomial.aeval (fun i : Fin h =>
    if hi : i.val < d then MvPolynomial.X ⟨i, hi⟩ else 0)

/-- Section `K[X_0, …, X_{d-1}] → K[X_0, …, X_{h-1}]`. -/
def coordLift (K : Type*) [Field K] (h d : ℕ) :
    MvPolynomial { i : Fin h // i.val < d } K →ₐ[K] MvPolynomial (Fin h) K :=
  MvPolynomial.aeval (fun i : { i : Fin h // i.val < d } => MvPolynomial.X i.val)

lemma sub_coordLift_coordProj_mem_coordIdeal (h d : ℕ) (f : MvPolynomial (Fin h) K) :
    f - coordLift K h d (coordProj K h d f) ∈ coordIdeal K h d := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [coordProj, coordLift]
  | add p q hp hq =>
    have hEq : (p + q) - coordLift K h d (coordProj K h d (p + q)) =
        (p - coordLift K h d (coordProj K h d p)) + (q - coordLift K h d (coordProj K h d q)) := by
      simp [map_add]; ring
    rw [hEq]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    by_cases hi : i.val < d
    · have hEq : p * X i - coordLift K h d (coordProj K h d (p * X i)) =
          (p - coordLift K h d (coordProj K h d p)) * X i := by
        simp [coordProj, coordLift, hi]; ring
      rw [hEq]
      exact Ideal.mul_mem_right _ _ hp
    · have hge : d ≤ i.val := Nat.le_of_not_lt hi
      have hEq : p * X i - coordLift K h d (coordProj K h d (p * X i)) = p * X i := by
        simp [coordProj, coordLift, hi]
      rw [hEq]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨⟨i, hge⟩, Set.mem_univ _, rfl⟩)

lemma ker_coordProj_eq_coordIdeal (h d : ℕ) :
    RingHom.ker (coordProj K h d).toRingHom = coordIdeal K h d := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hsub := sub_coordLift_coordProj_mem_coordIdeal (K := K) h d f
    have h0 : coordProj K h d f = 0 := hf
    rw [h0, map_zero, sub_zero] at hsub
    exact hsub
  · rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨⟨i, hi⟩, -, rfl⟩
    change coordProj K h d (X i) = 0
    simp [coordProj, not_lt.mpr hi]

lemma coordIdeal_isPrime (h d : ℕ) : (coordIdeal K h d).IsPrime := by
  rw [← ker_coordProj_eq_coordIdeal]
  exact RingHom.ker_isPrime _

lemma coordIdeal_strictMono (h : ℕ) {d₁ d₂ : ℕ} (hd : d₁ < d₂) (hd₂ : d₂ ≤ h) :
    coordIdeal K h d₂ < coordIdeal K h d₁ := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨⟨i, hi⟩, -, rfl⟩
    exact Ideal.subset_span ⟨⟨i, le_trans (le_of_lt hd) hi⟩, Set.mem_univ _, rfl⟩
  · intro hEq
    have hmem : (X ⟨d₁, lt_of_lt_of_le hd hd₂⟩ : MvPolynomial (Fin h) K) ∈ coordIdeal K h d₂ := by
      rw [hEq]
      exact Ideal.subset_span ⟨⟨⟨d₁, lt_of_lt_of_le hd hd₂⟩, le_rfl⟩, Set.mem_univ _, rfl⟩
    rw [← ker_coordProj_eq_coordIdeal, RingHom.mem_ker] at hmem
    change coordProj K h d₂ (X ⟨d₁, lt_of_lt_of_le hd hd₂⟩) = 0 at hmem
    simp only [coordProj, aeval_X] at hmem
    rw [dite_eq_left_of_eq_true (eq_true hd)] at hmem
    exact MvPolynomial.X_ne_zero _ hmem

lemma coordIdeal_height (h d : ℕ) (hd : d ≤ h) :
    (coordIdeal K h d).height = ((h - d : ℕ) : ℕ∞) := by
  classical
  apply le_antisymm
  · let s : Finset (MvPolynomial (Fin h) K) :=
      (Finset.univ.filter (fun i : Fin h => d ≤ i.val)).image MvPolynomial.X
    have hspan : coordIdeal K h d = Ideal.span (s : Set (MvPolynomial (Fin h) K)) := by
      unfold coordIdeal
      congr 1
      ext f
      simp [s]
    have hne : Ideal.span (s : Set (MvPolynomial (Fin h) K)) ≠ ⊤ := by
      rw [← hspan]
      exact (coordIdeal_isPrime (K := K) h d).ne_top
    have hle := Ideal.height_span_le_card_of_span_ne_top hne
    rw [← hspan] at hle
    refine le_trans hle ?_
    have hcard : s.card ≤ h - d := by
      refine le_trans Finset.card_image_le ?_
      have hfilt : (Finset.univ.filter (fun i : Fin h => d ≤ i.val)).card = h - d := by
        have hbij : (Finset.univ.filter (fun i : Fin h => d ≤ i.val)).card =
            (Finset.Ico d h).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
          · intro i₁ _ i₂ _ hEq
            exact Fin.ext hEq
          · intro n hn
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
            exact ⟨⟨n, h2⟩, by simp [h1], rfl⟩
        rw [hbij, Nat.card_Ico]
      omega
    exact_mod_cast hcard
  · let chain : LTSeries (PrimeSpectrum (MvPolynomial (Fin h) K)) :=
      { length := h - d
        toFun := fun j => ⟨coordIdeal K h (h - j.val), coordIdeal_isPrime h (h - j.val)⟩
        step := fun j => by
          change coordIdeal K h (h - j.castSucc.val) < coordIdeal K h (h - j.succ.val)
          have hlt : h - j.succ.val < h - j.castSucc.val := by
            have := j.isLt
            simp only [Fin.val_castSucc, Fin.val_succ]
            omega
          have hle : h - j.castSucc.val ≤ h := Nat.sub_le h _
          exact coordIdeal_strictMono h hlt hle }
    have htop : chain.last = ⟨coordIdeal K h d, coordIdeal_isPrime h d⟩ := by
      ext1
      change coordIdeal K h (h - (h - d)) = coordIdeal K h d
      rw [Nat.sub_sub_self hd]
    have hlt_le : (chain.length : ℕ∞) ≤
        Order.height (⟨coordIdeal K h d, coordIdeal_isPrime h d⟩ : PrimeSpectrum (MvPolynomial (Fin h) K)) := by
      rw [← htop]
      exact Order.length_le_height_last
    have hEq := PrimeSpectrum.height_eq_orderHeight (⟨coordIdeal K h d, coordIdeal_isPrime h d⟩ :
      PrimeSpectrum (MvPolynomial (Fin h) K))
    rw [← hEq] at hlt_le
    simpa [chain] using hlt_le

/-- Over an infinite field `K`, a multivariate polynomial vanishing on all of `σ → K` is zero. -/
lemma mvPoly_eq_zero_of_forall_eval_eq_zero [Infinite K] {σ : Type*} [Finite σ]
    (f : MvPolynomial σ K) (hf : ∀ v : σ → K, MvPolynomial.eval v f = 0) : f = 0 := by
  classical
  cases nonempty_fintype σ
  induction hcard : Fintype.card σ generalizing σ with
  | zero =>
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hcard
    have hC : ∀ g : MvPolynomial σ K, g = MvPolynomial.C (MvPolynomial.eval (fun x => isEmptyElim x) g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
      | mul_X p i _ => exact isEmptyElim i
    rw [hC f, hf (fun x => isEmptyElim x), map_zero]
  | succ n ih =>
    obtain ⟨s0⟩ : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
    let τ := { x : σ // x ≠ s0 }
    let eEquiv : σ ≃ Option τ :=
      { toFun := fun x => if hx : x = s0 then none else some ⟨x, hx⟩
        invFun := fun o => o.elim s0 Subtype.val
        left_inv := fun x => by by_cases hx : x = s0 <;> simp [hx]
        right_inv := fun o => by cases o with | none => simp | some y => simp [y.property] }
    let ψ : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial τ K) :=
      (MvPolynomial.renameEquiv K eEquiv).trans (MvPolynomial.optionEquivLeft K τ)
    have hcard_τ : Fintype.card τ = n := by
      have := Fintype.card_congr eEquiv
      simp only [Fintype.card_option, hcard] at this
      omega
    suffices hψ : ψ f = 0 by
      exact ψ.injective (by simpa using hψ)
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    change (ψ f).coeff k = (0 : Polynomial (MvPolynomial τ K)).coeff k
    simp only [Polynomial.coeff_zero]
    refine @ih τ _ ((ψ f).coeff k) ?_ (inferInstance : Fintype τ) hcard_τ
    intro w
    let poly : Polynomial K := (ψ f).map (MvPolynomial.eval w)
    have hall : ∀ a : K, poly.eval a = 0 := by
      intro a
      let v : σ → K := fun x => if hx : x = s0 then a else w ⟨x, hx⟩
      have heval : ∀ g : MvPolynomial σ K, ((ψ g).map (MvPolynomial.eval w)).eval a = MvPolynomial.eval v g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c => simp [ψ, MvPolynomial.optionEquivLeft]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
          congr 1
          by_cases hi : i = s0
          · subst hi
            simp [ψ, eEquiv, v, MvPolynomial.optionEquivLeft]
          · simp [ψ, eEquiv, v, hi, MvPolynomial.optionEquivLeft]
      rw [heval f]
      exact hf v
    have hpoly0 : poly = 0 := by
      by_contra hne
      have hfin : (poly.roots.toFinset : Set K).Finite := Finset.finite_toSet _
      have huniv : (Set.univ : Set K) ⊆ (poly.roots.toFinset : Set K) := by
        intro a _
        simp [Polynomial.mem_roots hne, hall a]
      exact Set.infinite_univ (hfin.subset huniv)
    have hcoeff := congrArg (fun P => P.coeff k) hpoly0
    simpa [poly, Polynomial.coeff_map] using hcoeff

/-- Over an infinite field `K`, the vanishing ideal of `coordSubspace K h d` is `coordIdeal K h d`. -/
lemma vanishingIdeal_coordSubspace [Infinite K] (h d : ℕ) :
    MvPolynomial.vanishingIdeal K (coordSubspace K h d : Set (Fin h → K)) = coordIdeal K h d := by
  apply le_antisymm
  · intro f hf
    rw [← ker_coordProj_eq_coordIdeal, RingHom.mem_ker]
    apply mvPoly_eq_zero_of_forall_eval_eq_zero
    intro w
    let v : Fin h → K := fun i => if hi : i.val < d then w ⟨i, hi⟩ else 0
    have hv : v ∈ (coordSubspace K h d : Set (Fin h → K)) := by
      intro i hi
      simp [v, not_lt.mpr hi]
    have hfv : MvPolynomial.aeval v f = 0 := hf v hv
    have hcomm : ∀ g : MvPolynomial (Fin h) K,
        MvPolynomial.eval w (coordProj K h d g) = MvPolynomial.aeval v g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp [coordProj]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp]
        congr 1
        by_cases hi : i.val < d <;> simp [coordProj, v, hi]
    change MvPolynomial.eval w (coordProj K h d f) = 0
    rw [hcomm f, hfv]
  · rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨⟨i, hi⟩, -, rfl⟩
    intro v hv
    simp [hv i hi]

/-- Linear change of variables on `MvPolynomial (Fin h) K` induced by a linear map `T`. -/
def linPolyMap {h : ℕ} (T : (Fin h → K) →ₗ[K] (Fin h → K)) :
    MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin h) K :=
  MvPolynomial.aeval (fun i : Fin h =>
    ∑ j : Fin h, MvPolynomial.C (T (Pi.single j 1) i) * MvPolynomial.X j)

lemma aeval_linPolyMap {h : ℕ} (T : (Fin h → K) →ₗ[K] (Fin h → K))
    (v : Fin h → K) (f : MvPolynomial (Fin h) K) :
    MvPolynomial.aeval v (linPolyMap T f) = MvPolynomial.aeval (T v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [linPolyMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    simp only [linPolyMap, aeval_X, map_sum, map_mul, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hv : v = ∑ j : Fin h, v j • Pi.single j (1 : K) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp [Finset.sum_apply, mul_comm]

lemma linPolyMap_comp {h : ℕ} (S T : (Fin h → K) →ₗ[K] (Fin h → K)) :
    (linPolyMap S).comp (linPolyMap T) = linPolyMap (T.comp S) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.coe_comp, Function.comp_apply, linPolyMap, aeval_X, map_sum, map_mul,
    aeval_C, MvPolynomial.algebraMap_eq]
  have hsum : ∀ j : Fin h,
      ∑ k : Fin h, (MvPolynomial.C (T (Pi.single k 1) i) : MvPolynomial (Fin h) K) *
        MvPolynomial.C (S (Pi.single j 1) k) =
      MvPolynomial.C ((T (S (Pi.single j 1))) i) := by
    intro j
    have hmul : ∀ k : Fin h,
        (MvPolynomial.C (T (Pi.single k 1) i) : MvPolynomial (Fin h) K) *
          MvPolynomial.C (S (Pi.single j 1) k) =
        MvPolynomial.C (T (Pi.single k 1) i * S (Pi.single j 1) k) :=
      fun k => (map_mul MvPolynomial.C _ _).symm
    simp_rw [hmul, ← map_sum]
    congr 1
    have hs : S (Pi.single j 1) = ∑ k : Fin h, (S (Pi.single j 1) k) • Pi.single k 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hs, map_sum]
    simp [Finset.sum_apply, mul_comm]
  calc ∑ k : Fin h, (MvPolynomial.C (T (Pi.single k 1) i) : MvPolynomial (Fin h) K) *
        ∑ j : Fin h, MvPolynomial.C (S (Pi.single j 1) k) * MvPolynomial.X j
      = ∑ j : Fin h, (∑ k : Fin h, (MvPolynomial.C (T (Pi.single k 1) i) : MvPolynomial (Fin h) K) *
          MvPolynomial.C (S (Pi.single j 1) k)) * MvPolynomial.X j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ j : Fin h, MvPolynomial.C ((T (S (Pi.single j 1))) i) * MvPolynomial.X j := by
        simp_rw [hsum]
    _ = _ := by simp [LinearMap.comp_apply]

lemma linPolyMap_id {h : ℕ} :
    linPolyMap (LinearMap.id : (Fin h → K) →ₗ[K] (Fin h → K)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linPolyMap, Pi.single_apply]

/-- Linear change of variables algebra equivalence induced by a linear equivalence `e`. -/
def linPolyEquiv {h : ℕ} (e : (Fin h → K) ≃ₗ[K] (Fin h → K)) :
    MvPolynomial (Fin h) K ≃ₐ[K] MvPolynomial (Fin h) K :=
  AlgEquiv.ofAlgHom (linPolyMap e.toLinearMap) (linPolyMap e.symm.toLinearMap)
    (by
      rw [linPolyMap_comp]
      have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext v i; simp
      rw [hcomp, linPolyMap_id])
    (by
      rw [linPolyMap_comp]
      have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext v i; simp
      rw [hcomp, linPolyMap_id])

/-- Every `d`-dimensional subspace `W ⊆ K^h` is carried to `coordSubspace K h d` by a
linear automorphism `e : K^h ≃ₗ[K] K^h`. -/
lemma exists_linearEquiv_coordSubspace {h : ℕ} (W : Submodule K (Fin h → K)) :
    ∃ e : (Fin h → K) ≃ₗ[K] (Fin h → K),
      ∀ v, v ∈ W ↔ e v ∈ coordSubspace K h (Module.finrank K W) := by
  classical
  set d := Module.finrank K W
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hd_le : d ≤ h := by
    have := Submodule.finrank_le W
    simpa [Module.finrank_fin_fun] using this
  have hd' : Module.finrank K W' = h - d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at hadd
    omega
  let bW : Module.Basis (Fin d) K W := Module.finBasis K W
  let bW' : Module.Basis (Fin (h - d)) K W' :=
    (Module.finBasis K W').reindex (finCongr hd')
  let eSum : Fin d ⊕ Fin (h - d) ≃ Fin h :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd_le))
  let bFull : Module.Basis (Fin h) K (Fin h → K) :=
    ((bW.prod bW').map (Submodule.prodEquivOfIsCompl W W' hcompl)).reindex eSum
  have hbFull_inl : ∀ j : Fin d, bFull (eSum (Sum.inl j)) = (bW j : Fin h → K) := by
    intro j
    simp only [bFull, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Module.Basis.prod_apply]
    change W.subtype (bW j) + W'.subtype 0 = (bW j : Fin h → K)
    simp
  refine ⟨bFull.equivFun, fun v => ?_⟩
  constructor
  · intro hv i hi
    have hv_eq : v = ∑ j : Fin d, bW.repr ⟨v, hv⟩ j • bFull (eSum (Sum.inl j)) := by
      have h1 : (⟨v, hv⟩ : W) = ∑ j : Fin d, bW.repr ⟨v, hv⟩ j • bW j := (bW.sum_repr ⟨v, hv⟩).symm
      have h2 := congrArg W.subtype h1
      rw [map_sum] at h2
      simpa only [Submodule.coe_subtype, map_smul, hbFull_inl] using h2
    rw [hv_eq, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self]
    apply Finset.sum_eq_zero
    intro j _
    have hne : eSum (Sum.inl j) ≠ i := by
      intro hEq
      have hval := congrArg Fin.val hEq
      simp only [eSum, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd] at hval
      omega
    simp [hne]
  · intro hcs
    have hv_eq : v = ∑ i : Fin h, bFull.equivFun v i • bFull i := (bFull.sum_equivFun v).symm
    rw [hv_eq]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val < d
    · apply Submodule.smul_mem
      have hidx : eSum (Sum.inl ⟨i.val, hi⟩) = i := by
        ext
        simp [eSum]
      rw [← hidx, hbFull_inl]
      exact (bW ⟨i.val, hi⟩).property
    · have h0 : bFull.equivFun v i = 0 := hcs i (Nat.le_of_not_lt hi)
      rw [h0, zero_smul]
      exact W.zero_mem

/-- Over an infinite field `K`, the vanishing ideal of a linear subspace `W ⊆ K^h` is prime
of height `h - dim_K(W)`. -/
lemma vanishingIdeal_submodule_isPrime_and_height [Infinite K] {h : ℕ}
    (W : Submodule K (Fin h → K)) :
    (MvPolynomial.vanishingIdeal K (W : Set (Fin h → K))).IsPrime ∧
    (MvPolynomial.vanishingIdeal K (W : Set (Fin h → K))).height =
      ((h - Module.finrank K W : ℕ) : ℕ∞) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_coordSubspace W
  let Φ := linPolyEquiv e.symm
  have hΦ_apply : ∀ f, Φ.toRingEquiv f = linPolyMap e.symm.toLinearMap f := fun _ => rfl
  have hcomap : MvPolynomial.vanishingIdeal K (W : Set (Fin h → K)) =
      (coordIdeal K h (Module.finrank K W)).comap Φ.toRingEquiv.toRingHom := by
    rw [← vanishingIdeal_coordSubspace (K := K) h (Module.finrank K W)]
    ext f
    simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.mem_vanishingIdeal_iff, SetLike.mem_coe, hΦ_apply]
    constructor
    · intro hf w hw
      have hpre : e.symm w ∈ W := (he (e.symm w)).mpr (by simpa using hw)
      rw [aeval_linPolyMap]
      exact hf (e.symm w) hpre
    · intro hf v hv
      have := hf (e v) ((he v).mp hv)
      rw [aeval_linPolyMap] at this
      simpa using this
  have hcoord_prime : (coordIdeal K h (Module.finrank K W)).IsPrime :=
    coordIdeal_isPrime h (Module.finrank K W)
  have hprime : (MvPolynomial.vanishingIdeal K (W : Set (Fin h → K))).IsPrime := by
    rw [hcomap]
    exact hcoord_prime.comap Φ.toRingEquiv.toRingHom
  have hht : (MvPolynomial.vanishingIdeal K (W : Set (Fin h → K))).height =
      ((h - Module.finrank K W : ℕ) : ℕ∞) := by
    rw [hcomap]
    have hEq := RingEquiv.height_comap Φ.toRingEquiv (coordIdeal K h (Module.finrank K W))
    rw [RingEquiv.toRingHom_eq_coe, hEq]
    have hd_le : Module.finrank K W ≤ h := by
      have := Submodule.finrank_le W
      simpa [Module.finrank_fin_fun] using this
    exact coordIdeal_height h (Module.finrank K W) hd_le
  exact ⟨hprime, hht⟩

end LinearIdeals

section BaseChangeHeight

/-- Scalar extension of `𝔽_p`-subspace preserves dimension over `𝔽̄_p`. -/
theorem linearSubspaceExtension_finrank (p h : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) (Fin h → ZMod p)) :
    Module.finrank (AlgebraicClosure (ZMod p)) (linearSubspaceExtension p h L) =
      Module.finrank (ZMod p) L := by
  classical
  set K := AlgebraicClosure (ZMod p)
  set φ := algebraMap (ZMod p) K
  let mapV : (Fin h → ZMod p) → (Fin h → K) := fun v i => φ (v i)
  set d := Module.finrank (ZMod p) L
  obtain ⟨L', hcompl⟩ := Submodule.exists_isCompl L
  have hd_le : d ≤ h := by
    have := Submodule.finrank_le L
    simpa [Module.finrank_fin_fun] using this
  have hd' : Module.finrank (ZMod p) L' = h - d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at hadd
    omega
  let bL : Module.Basis (Fin d) (ZMod p) L := Module.finBasis (ZMod p) L
  let bL' : Module.Basis (Fin (h - d)) (ZMod p) L' :=
    (Module.finBasis (ZMod p) L').reindex (finCongr hd')
  let eSum : Fin d ⊕ Fin (h - d) ≃ Fin h :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd_le))
  let bFull : Module.Basis (Fin h) (ZMod p) (Fin h → ZMod p) :=
    ((bL.prod bL').map (Submodule.prodEquivOfIsCompl L L' hcompl)).reindex eSum
  have hbFull_inl : ∀ r : Fin d, bFull (eSum (Sum.inl r)) = (bL r : Fin h → ZMod p) := by
    intro r
    simp only [bFull, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Module.Basis.prod_apply]
    change L.subtype (bL r) + L'.subtype 0 = (bL r : Fin h → ZMod p)
    simp
  let fam : Fin d → linearSubspaceExtension p h L :=
    fun j => ⟨mapV (bL j : Fin h → ZMod p),
      Submodule.subset_span ⟨(bL j : Fin h → ZMod p), (bL j).property, rfl⟩⟩
  have hlin_fam : LinearIndependent K fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hg_val : ∑ r : Fin d, g r • mapV (bL r : Fin h → ZMod p) = 0 := by
      have h1 := congrArg (linearSubspaceExtension p h L).subtype hg
      rw [map_sum, map_zero] at h1
      simpa [fam] using h1
    let w : Fin h → ZMod p := fun i => bFull.repr (Pi.single i 1) (eSum (Sum.inl j))
    have hpair : ∀ r : Fin d, ∑ i : Fin h, (bL r : Fin h → ZMod p) i * w i = if r = j then 1 else 0 := by
      intro r
      have hexp : (bL r : Fin h → ZMod p) = ∑ i : Fin h, (bL r : Fin h → ZMod p) i • Pi.single i 1 := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      have hrepr : bFull.repr (bL r : Fin h → ZMod p) (eSum (Sum.inl j)) =
          ∑ i : Fin h, (bL r : Fin h → ZMod p) i * w i := by
        conv_lhs => rw [hexp, map_sum]
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w]
      rw [← hrepr, ← hbFull_inl r, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne : eSum (Sum.inl r) ≠ eSum (Sum.inl j) := fun h => hrj (Sum.inl.inj (eSum.injective h))
        simp [hrj, Ne.symm hne]
    have hzero : ∑ i : Fin h, (∑ r : Fin d, g r • mapV (bL r : Fin h → ZMod p)) i * φ (w i) = 0 := by
      rw [hg_val]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc] at hzero
    rw [Finset.sum_comm] at hzero
    have hinner : ∀ r : Fin d,
        ∑ i : Fin h, g r * (mapV (bL r : Fin h → ZMod p) i * φ (w i)) =
        if r = j then g r else 0 := by
      intro r
      rw [← Finset.mul_sum]
      have hsum_eq : ∑ i : Fin h, mapV (bL r : Fin h → ZMod p) i * φ (w i) =
          φ (∑ i : Fin h, (bL r : Fin h → ZMod p) i * w i) := by
        simp [mapV, map_sum, map_mul]
      rw [hsum_eq, hpair r]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun r _ => hinner r)] at hzero
    simpa using hzero
  have hspan_fam : Submodule.span K (Set.range fam) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : Fin h → K) ∈ linearSubspaceExtension p h L := x.property
    unfold linearSubspaceExtension at hx
    have hle : Submodule.span K (mapV '' (L : Set (Fin h → ZMod p))) ≤
        Submodule.map (linearSubspaceExtension p h L).subtype (Submodule.span K (Set.range fam)) := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      have hv_eq : (⟨v, hv⟩ : L) = ∑ j : Fin d, bL.repr ⟨v, hv⟩ j • bL j :=
        (bL.sum_repr ⟨v, hv⟩).symm
      have hv_val : v = ∑ j : Fin d, bL.repr ⟨v, hv⟩ j • (bL j : Fin h → ZMod p) := by
        have h1 := congrArg L.subtype hv_eq
        rw [map_sum] at h1
        simpa only [Submodule.coe_subtype, map_smul] using h1
      have hmap : mapV v = ∑ j : Fin d, φ (bL.repr ⟨v, hv⟩ j) • (fam j : Fin h → K) := by
        ext i
        change φ (v i) = _
        conv_lhs => rw [hv_val]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, fam, mapV]
      rw [hmap]
      refine ⟨∑ j : Fin d, φ (bL.repr ⟨v, hv⟩ j) • fam j, ?_, ?_⟩
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => rfl
    obtain ⟨y, hy, hyx⟩ := hle hx
    have : y = x := Subtype.ext hyx
    rwa [← this]
  let bExt : Module.Basis (Fin d) K (linearSubspaceExtension p h L) :=
    Module.Basis.mk hlin_fam (le_of_eq hspan_fam.symm)
  rw [Module.finrank_eq_card_basis bExt, Fintype.card_fin]

/-- Scalar extension `𝔽_p[t_1, …, t_h] → 𝔽̄_p[t_1, …, t_h]` preserves ideal height. -/
lemma height_map_algebraicClosure (p h : ℕ) [Fact p.Prime]
    (I : Ideal (MvPolynomial (Fin h) (ZMod p))) :
    (I.map (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))).height =
      I.height := by
  classical
  set k := ZMod p
  set K := AlgebraicClosure k
  set ι : MvPolynomial (Fin h) k →+* MvPolynomial (Fin h) K :=
    MvPolynomial.map (algebraMap k K)
  let _ : Algebra (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) := ι.toAlgebra
  have hAlgMap : algebraMap (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) = ι := rfl
  have hInj : Function.Injective ι := MvPolynomial.map_injective _ (RingHom.injective (algebraMap k K))
  have hInt : Algebra.IsIntegral (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) := by
    refine ⟨fun f => ?_⟩
    induction f using MvPolynomial.induction_on with
    | C a =>
      have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
      obtain ⟨P, hPmonic, hPeval⟩ := ha
      refine ⟨P.map (MvPolynomial.C : k →+* MvPolynomial (Fin h) k),
        hPmonic.map _, ?_⟩
      have hcomp : (algebraMap (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K)).comp MvPolynomial.C =
          MvPolynomial.C.comp (algebraMap k K) := by
        ext x; simp [hAlgMap, ι]
      rw [Polynomial.eval₂_map, hcomp]
      have hmap0 := congrArg (MvPolynomial.C (σ := Fin h)) hPeval
      have heval2 : Polynomial.eval₂ (MvPolynomial.C.comp (algebraMap k K)) (MvPolynomial.C a) P =
          MvPolynomial.C (Polynomial.eval₂ (algebraMap k K) a P) :=
        (Polynomial.hom_eval₂ P (algebraMap k K) (MvPolynomial.C : K →+* MvPolynomial (Fin h) K) a).symm
      rw [heval2]
      simpa using hmap0
    | add f g hf hg => exact hf.add hg
    | mul_X f i hf =>
      have hXi : IsIntegral (MvPolynomial (Fin h) k) (MvPolynomial.X i : MvPolynomial (Fin h) K) := by
        have hEq : (MvPolynomial.X i : MvPolynomial (Fin h) K) =
            algebraMap (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) (MvPolynomial.X i) := by
          simp [hAlgMap, ι]
        rw [hEq]
        exact isIntegral_algebraMap
      exact hf.mul hXi
  have hFree : Module.Free (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) := by
    let bK := Module.Basis.ofVectorSpace k K
    let bIdx := Module.Basis.ofVectorSpaceIndex k K
    let toF : MvPolynomial (Fin h) K → (bIdx →₀ MvPolynomial (Fin h) k) := fun f =>
      Finsupp.onFinset (f.support.biUnion (fun m => (bK.repr (f.coeff m)).support))
        (fun j => ∑ m ∈ f.support, MvPolynomial.monomial m (bK.repr (f.coeff m) j))
        (by
          intro j hj
          rw [Finset.mem_biUnion]
          by_contra hnone
          push Not at hnone
          apply hj
          apply Finset.sum_eq_zero
          intro m hm
          have h0 : bK.repr (f.coeff m) j = 0 := Finsupp.notMem_support_iff.mp (hnone m hm)
          simp [h0])
    let ofF : (bIdx →₀ MvPolynomial (Fin h) k) →ₗ[MvPolynomial (Fin h) k] MvPolynomial (Fin h) K :=
      Finsupp.linearCombination (MvPolynomial (Fin h) k)
        (fun j : bIdx => (MvPolynomial.C (bK j) : MvPolynomial (Fin h) K))
    have hcoeff_ofF : ∀ (g : bIdx →₀ MvPolynomial (Fin h) k) (m : Fin h →₀ ℕ),
        (ofF g).coeff m = ∑ j ∈ g.support, algebraMap k K ((g j).coeff m) * bK j := by
      intro g m
      simp only [ofF, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def, hAlgMap,
        MvPolynomial.coeff_sum, ι]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
    have hleft : ∀ g : bIdx →₀ MvPolynomial (Fin h) k, toF (ofF g) = g := by
      intro g
      ext j m
      change (∑ m' ∈ (ofF g).support, MvPolynomial.monomial m' (bK.repr ((ofF g).coeff m') j)).coeff m = (g j).coeff m
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq]
      have hrepr_ofF : bK.repr ((ofF g).coeff m) j = (g j).coeff m := by
        rw [hcoeff_ofF, map_sum]
        change (∑ i ∈ g.support, bK.repr (algebraMap k K ((g i).coeff m) * bK i)) j = (g j).coeff m
        rw [sum_apply]
        have hterm : ∀ i ∈ g.support,
            bK.repr (algebraMap k K ((g i).coeff m) * bK i) j = if i = j then (g i).coeff m else 0 := by
          intro i _
          have : algebraMap k K ((g i).coeff m) * bK i = ((g i).coeff m) • bK i := by
            rw [Algebra.smul_def]
          rw [this, map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        rw [Finset.sum_congr rfl hterm]
        simp only [Finset.sum_ite_eq']
        by_cases hj : j ∈ g.support
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj, Finsupp.notMem_support_iff.mp hj]
          simp
      by_cases hm : m ∈ (ofF g).support
      · rw [ite_eq_left hm, hrepr_ofF]
      · rw [ite_eq_right hm]
        have h0 : (ofF g).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
        rw [h0, map_zero, zero_apply] at hrepr_ofF
        exact hrepr_ofF
    have hright : ∀ f : MvPolynomial (Fin h) K, ofF (toF f) = f := by
      intro f
      ext m
      rw [hcoeff_ofF]
      have hsupp : (toF f).support ⊆ f.support.biUnion (fun m' => (bK.repr (f.coeff m')).support) :=
        Finsupp.support_onFinset_subset
      rw [Finset.sum_subset hsupp]
      · have hval : ∀ j ∈ f.support.biUnion (fun m' => (bK.repr (f.coeff m')).support),
            ((toF f) j).coeff m = bK.repr (f.coeff m) j := by
          intro j _
          change (∑ m' ∈ f.support, MvPolynomial.monomial m' (bK.repr (f.coeff m') j)).coeff m = _
          rw [MvPolynomial.coeff_sum]
          simp_rw [MvPolynomial.coeff_monomial]
          rw [Finset.sum_ite_eq]
          by_cases hm : m ∈ f.support
          · rw [ite_eq_left hm]
          · rw [ite_eq_right hm, MvPolynomial.notMem_support_iff.mp hm, map_zero, zero_apply]
        rw [Finset.sum_congr rfl (fun j hj => by rw [hval j hj])]
        by_cases hm : m ∈ f.support
        · have hsub : (bK.repr (f.coeff m)).support ⊆
              f.support.biUnion (fun m' => (bK.repr (f.coeff m')).support) :=
            Finset.subset_biUnion_of_mem (fun m' => (bK.repr (f.coeff m')).support) hm
          rw [← Finset.sum_subset hsub]
          · have hsum := bK.linearCombination_repr (f.coeff m)
            simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using hsum
          · intro j _ hj
            simp [Finsupp.notMem_support_iff.mp hj]
        · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
          simp
      · intro j _ hj
        simp [Finsupp.notMem_support_iff.mp hj]
    let eLin : (bIdx →₀ MvPolynomial (Fin h) k) ≃ₗ[MvPolynomial (Fin h) k] MvPolynomial (Fin h) K :=
      LinearEquiv.ofBijective ofF ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
    exact Module.Free.of_basis (Module.Basis.ofRepr eLin.symm)
  have : Module.Flat (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) := Module.Flat.of_free
  have : Algebra.HasGoingDown (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    Algebra.HasGoingDown.of_flat
  have hprime_ht : ∀ (Q : Ideal (MvPolynomial (Fin h) K)) [Q.IsPrime],
      Q.height = (Q.comap ι).height := by
    intro Q hQ
    have hQ_eq : Q.height = Order.height (⟨Q, hQ⟩ : PrimeSpectrum (MvPolynomial (Fin h) K)) :=
      PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩
    have hQc_eq : (Q.comap ι).height =
        Order.height (⟨Q.comap ι, hQ.comap ι⟩ : PrimeSpectrum (MvPolynomial (Fin h) k)) :=
      PrimeSpectrum.height_eq_orderHeight ⟨Q.comap ι, hQ.comap ι⟩
    rw [hQ_eq, hQc_eq]
    apply le_antisymm
    · simp only [Order.height, iSup_le_iff]
      intro s hs
      let s' : LTSeries (PrimeSpectrum (MvPolynomial (Fin h) k)) :=
        { length := s.length
          toFun := fun j => ⟨(s j).asIdeal.comap ι, (s j).isPrime.comap ι⟩
          step := fun j => by
            have hlt : (s j.castSucc).asIdeal < (s j.succ).asIdeal := s.step j
            change (s j.castSucc).asIdeal.comap ι < (s j.succ).asIdeal.comap ι
            exact IsIntegral.under_lt_under hlt }
      have hlast' : s'.last ≤ ⟨Q.comap ι, hQ.comap ι⟩ :=
        Ideal.comap_mono hs
      have hlen : (s'.length : ℕ∞) ≤ Order.height s'.last := Order.length_le_height_last
      exact le_trans hlen (Order.height_mono hlast')
    · simp only [Order.height, iSup_le_iff]
      intro s hs
      have : Q.LiesOver (Q.comap ι) := ⟨rfl⟩
      obtain ⟨Q', hQ'_le, hQ'_prime, hQ'_over⟩ :=
        Ideal.exists_ideal_le_liesOver_of_le Q hs
      obtain ⟨t, ht_len, ht_last, _⟩ :=
        Ideal.exists_ltSeries_of_hasGoingDown s Q'
      have hle_t : (s.length : ℕ∞) ≤
          Order.height (⟨Q', hQ'_prime⟩ : PrimeSpectrum (MvPolynomial (Fin h) K)) := by
        rw [← ht_len, ← ht_last]
        exact Order.length_le_height_last
      exact le_trans hle_t (Order.height_mono (show (⟨Q', hQ'_prime⟩ : PrimeSpectrum _) ≤ ⟨Q, hQ⟩ from hQ'_le))
  apply le_antisymm
  · by_cases hI : I = ⊤
    · simp [hI]
    · have hfin : I.height ≠ ⊤ := Ideal.height_ne_top hI
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hfin
      have hIn : I.height = n := hn
      obtain ⟨P, hPprime, hIP, hPht⟩ := Ideal.exists_isPrime_height_eq hIn
      have hbot_le : (⊥ : Ideal (MvPolynomial (Fin h) K)).comap ι ≤ P := by
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_bot] at hx
        have hx0 : x = 0 := hInj (by simpa [ι] using hx)
        rw [hx0]
        exact P.zero_mem
      obtain ⟨Q, _, hQprime, hQover⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (MvPolynomial (Fin h) K)) hbot_le
      have hQcomap : Q.comap ι = P := hQover
      have hmap_le : I.map ι ≤ Q := by
        rw [Ideal.map_le_iff_le_comap, hQcomap]
        exact hIP
      calc (I.map ι).height ≤ Q.height := Ideal.height_mono hmap_le
        _ = (Q.comap ι).height := hprime_ht Q
        _ = P.height := by rw [hQcomap]
        _ = I.height := by rw [hPht, hIn]
  · rw [Ideal.height_eq_inf_minimalPrimes (I := I.map ι)]
    refine le_iInf fun Q => le_iInf fun hQ => ?_
    have hQprime : Q.IsPrime := hQ.1.1
    have hIle : I ≤ Q.comap ι := Ideal.map_le_iff_le_comap.mp hQ.1.2
    calc I.height ≤ (Q.comap ι).height := Ideal.height_mono hIle
      _ = Q.height := (hprime_ht Q).symm

end BaseChangeHeight

section AdditiveFactorization

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Coordinatewise Frobenius map `v ↦ (v_1^p, …, v_h^p)`. -/
def frobVec (p : ℕ) {h : ℕ} (v : Fin h → K) : Fin h → K :=
  fun i => v i ^ p

/-- Linearized binomial operator `T ↦ T + u T^p` as a univariate polynomial over `K`. -/
def linStepPoly (p : ℕ) (u : K) : Polynomial K :=
  Polynomial.X + Polynomial.C u * Polynomial.X ^ p

/-- Composition of a list of linearized steps `L(u_k) ∘ ⋯ ∘ L(u_1)`. -/
def linStepList (p : ℕ) : List K → Polynomial K
  | [] => Polynomial.X
  | u :: us => (linStepList p us).comp (linStepPoly p u)

/-- Finite-sum Freshman's dream in characteristic `p`. -/
lemma finset_sum_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- Every separable monic-at-linear additive polynomial `T + c_1 T^p + ⋯ + c_m T^{p^m}` (`c_m ≠ 0`)
over an algebraically closed field of characteristic `p` factors as a composition of `m` steps
`T ↦ T + u_j T^p`. -/
lemma additive_poly_factorization (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ (m : ℕ) (c : Fin (m + 1) → K), c 0 = 1 → c ⟨m, Nat.lt_succ_self m⟩ ≠ 0 →
      ∃ us : List K, us.length = m ∧
        linStepList p us = ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (p ^ j.val) := by
  intro m
  induction m with
  | zero =>
    intro c hc0 _
    refine ⟨[], rfl, ?_⟩
    simp [linStepList, hc0]
  | succ m ih =>
    intro c hc0 hcm
    have hp : p.Prime := Fact.out
    let P : Polynomial K := ∑ j : Fin (m + 2), Polynomial.C (c j) * Polynomial.X ^ (p ^ j.val)
    have hcoeff_P : ∀ d : ℕ, P.coeff d =
        ∑ j : Fin (m + 2), if d = p ^ j.val then c j else 0 := by
      intro d
      change (Polynomial.lcoeff K d) P = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> simp
    have hP_coeff_1 : P.coeff 1 = 1 := by
      rw [hcoeff_P 1]
      have hterm : ∀ j : Fin (m + 2), (if 1 = p ^ j.val then c j else 0) = if j = 0 then 1 else 0 := by
        intro j
        by_cases hj : j = 0
        · subst hj; simp [hc0]
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
          have hgt : 1 < p ^ j.val := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hjpos)
          simp [ne_of_lt hgt, hj]
      simp [Finset.sum_congr rfl (fun j _ => hterm j)]
    have hP_deg_ge : p ^ (m + 1) ≤ P.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff_P (p ^ (m + 1))]
      have hterm : ∀ j : Fin (m + 2),
          (if p ^ (m + 1) = p ^ j.val then c j else 0) =
          if j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ then c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ else 0 := by
        intro j
        by_cases hj : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
        · subst hj; simp
        · have hne : p ^ (m + 1) ≠ p ^ j.val := by
            intro hEq
            have := Nat.pow_right_injective hp.two_le hEq
            exact hj (Fin.ext this.symm)
          simp [hne, hj]
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simpa using hcm
    have hP_ne0 : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hP_coeff_1
      exact zero_ne_one hP_coeff_1
    have hexists_root : ∃ α : K, α ≠ 0 ∧ P.eval α = 0 := by
      have hP0_coeff : P.coeff 0 = 0 := by
        rw [hcoeff_P 0]
        apply Finset.sum_eq_zero
        intro j _
        have hpos : 0 < p ^ j.val := pow_pos hp.pos _
        simp [Nat.ne_of_lt hpos]
      have hX_dvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr hP0_coeff
      obtain ⟨R, hPR⟩ := hX_dvd
      have hR_deg : 0 < R.natDegree := by
        have hRne : R ≠ 0 := fun h0 => hP_ne0 (by simp [hPR, h0])
        have hnd : P.natDegree = 1 + R.natDegree := by
          rw [hPR, Polynomial.natDegree_X_mul hRne, add_comm]
        have hp2 : 2 ≤ p ^ (m + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero m) p)
        omega
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root R (by
        rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hR_deg)]
        exact_mod_cast (Nat.ne_of_gt hR_deg))
      have hα_ne : α ≠ 0 := by
        intro h0
        subst h0
        have hR0 : R.coeff 0 = 1 := by
          have h1 := congrArg (fun Q => Q.coeff 1) hPR
          have h2 : (Polynomial.X * R).coeff 1 = R.coeff 0 := by simp
          rw [h2, hP_coeff_1] at h1
          exact h1.symm
        have hR0' : R.coeff 0 = 0 := by
          have hr : R.eval 0 = 0 := Polynomial.IsRoot.def.mp hα
          rwa [← Polynomial.coeff_zero_eq_eval_zero] at hr
        rw [hR0] at hR0'
        exact one_ne_zero hR0'
      refine ⟨α, hα_ne, ?_⟩
      rw [hPR, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.IsRoot.def.mp hα, mul_zero]
    obtain ⟨α, hα_ne, hα_root⟩ := hexists_root
    let u0 : K := -(α ^ (p - 1))⁻¹
    have hstep_α : (linStepPoly p u0).eval α = 0 := by
      simp only [linStepPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, u0]
      have hpow : α ^ p = α * α ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, pow_succ]
        ring
      rw [hpow]
      have hne : α ^ (p - 1) ≠ 0 := pow_ne_zero _ hα_ne
      field_simp [hne]
      ring
    let bRec : ℕ → K := fun n => Nat.rec (1 : K)
      (fun k bk => (if hk : k + 1 < m + 2 then c ⟨k + 1, hk⟩ else 0) - bk * u0 ^ (p ^ k)) n
    let b : Fin (m + 1) → K := fun j => bRec j.val
    have hb0 : b 0 = 1 := rfl
    have hbrec : ∀ j : Fin m,
        b j.succ + b j.castSucc * u0 ^ (p ^ j.val) = c ⟨j.val + 1, by omega⟩ := by
      intro j
      change bRec (j.val + 1) + bRec j.val * u0 ^ (p ^ j.val) = c ⟨j.val + 1, by omega⟩
      have hlt : j.val + 1 < m + 2 := by omega
      simp only [bRec, dite_eq_left_of_eq_true (eq_true hlt)]
      ring
    let Q : Polynomial K := ∑ j : Fin (m + 1), Polynomial.C (b j) * Polynomial.X ^ (p ^ j.val)
    have hcomp_eq : Q.comp (linStepPoly p u0) =
        P + Polynomial.C (b ⟨m, Nat.lt_succ_self m⟩ * u0 ^ (p ^ m) - c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) *
          Polynomial.X ^ (p ^ (m + 1)) := by
      have hfresh : ∀ k : ℕ, (linStepPoly p u0) ^ (p ^ k) =
          Polynomial.X ^ (p ^ k) + Polynomial.C (u0 ^ (p ^ k)) * Polynomial.X ^ (p ^ (k + 1)) := by
        intro k
        unfold linStepPoly
        rw [add_pow_char_pow, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_succ']
      simp only [Q, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      simp_rw [hfresh, mul_add, ← mul_assoc, ← Polynomial.C_mul]
      rw [Finset.sum_add_distrib]
      rw [Fin.sum_univ_succ (f := fun j : Fin (m + 1) => Polynomial.C (b j) * Polynomial.X ^ (p ^ j.val))]
      rw [Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) =>
        Polynomial.C (b j * u0 ^ (p ^ j.val)) * Polynomial.X ^ (p ^ (j.val + 1)))]
      have hmid :
          (∑ j : Fin m, Polynomial.C (b j.succ) * Polynomial.X ^ (p ^ j.succ.val)) +
          (∑ j : Fin m, Polynomial.C (b j.castSucc * u0 ^ (p ^ j.castSucc.val)) *
            Polynomial.X ^ (p ^ (j.castSucc.val + 1))) =
          ∑ j : Fin m, Polynomial.C (c ⟨j.val + 1, by omega⟩) * Polynomial.X ^ (p ^ (j.val + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [← add_mul, ← map_add, hbrec j]
      have hP_split : P = Polynomial.C (c 0) * Polynomial.X ^ (p ^ 0) +
          (∑ j : Fin m, Polynomial.C (c ⟨j.val + 1, by omega⟩) * Polynomial.X ^ (p ^ (j.val + 1))) +
          Polynomial.C (c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) * Polynomial.X ^ (p ^ (m + 1)) := by
        unfold P
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hlast_eq : (Fin.last m).succ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
        have hcast_eq : ∀ j : Fin m, j.castSucc.succ = ⟨j.val + 1, by omega⟩ := fun _ => rfl
        simp only [Fin.val_zero, hlast_eq, hcast_eq]
        ring
      rw [hP_split, hc0, hb0]
      have hlast_b : Fin.last m = ⟨m, Nat.lt_succ_self m⟩ := rfl
      simp only [Fin.val_zero, hlast_b]
      calc (Polynomial.C 1 * Polynomial.X ^ (p ^ 0) +
              ∑ x : Fin m, Polynomial.C (b x.succ) * Polynomial.X ^ (p ^ x.succ.val)) +
            ((∑ x : Fin m, Polynomial.C (b x.castSucc * u0 ^ (p ^ x.castSucc.val)) *
                Polynomial.X ^ (p ^ (x.castSucc.val + 1))) +
              Polynomial.C (b ⟨m, Nat.lt_succ_self m⟩ * u0 ^ (p ^ m)) * Polynomial.X ^ (p ^ (m + 1)))
          = Polynomial.C 1 * Polynomial.X ^ (p ^ 0) +
            ((∑ x : Fin m, Polynomial.C (b x.succ) * Polynomial.X ^ (p ^ x.succ.val)) +
              (∑ x : Fin m, Polynomial.C (b x.castSucc * u0 ^ (p ^ x.castSucc.val)) *
                Polynomial.X ^ (p ^ (x.castSucc.val + 1)))) +
            Polynomial.C (b ⟨m, Nat.lt_succ_self m⟩ * u0 ^ (p ^ m)) * Polynomial.X ^ (p ^ (m + 1)) := by
            ring
        _ = Polynomial.C 1 * Polynomial.X ^ (p ^ 0) +
            (∑ j : Fin m, Polynomial.C (c ⟨j.val + 1, by omega⟩) * Polynomial.X ^ (p ^ (j.val + 1))) +
            Polynomial.C (b ⟨m, Nat.lt_succ_self m⟩ * u0 ^ (p ^ m)) * Polynomial.X ^ (p ^ (m + 1)) := by
            rw [hmid]
        _ = _ := by
            simp only [map_sub]
            ring
    have hQ0 : Q.eval 0 = 0 := by
      change (Polynomial.evalRingHom 0) Q = 0
      unfold Q
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      simp [zero_pow (Nat.ne_of_gt (pow_pos hp.pos _))]
    have heval_α := congrArg (fun F => F.eval α) hcomp_eq
    rw [Polynomial.eval_comp, hstep_α, hQ0, Polynomial.eval_add, hα_root, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at heval_α
    have hdiff0 : b ⟨m, Nat.lt_succ_self m⟩ * u0 ^ (p ^ m) - c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = 0 := by
      have hmul0 : (b ⟨m, Nat.lt_succ_self m⟩ * u0 ^ (p ^ m) - c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) *
          α ^ (p ^ (m + 1)) = 0 := heval_α.symm
      exact (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero _ hα_ne)
    have hbm_ne : b ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdiff0
      exact hcm hdiff0
    obtain ⟨us, hus_len, hus_eq⟩ := ih b hb0 hbm_ne
    refine ⟨u0 :: us, by simp [hus_len], ?_⟩
    simp only [linStepList, hus_eq]
    rw [hcomp_eq, hdiff0, map_zero, zero_mul, add_zero]

/-- In an algebraically closed field of characteristic `p`, `α^p - α = c` is always solvable. -/
lemma exists_artin_schreier (p : ℕ) [Fact p.Prime] (c : K) :
    ∃ α : K, α ^ p - α = c := by
  have hp : p.Prime := Fact.out
  let P_as : Polynomial K := Polynomial.X ^ p - Polynomial.X - Polynomial.C c
  have h1 : (Polynomial.X ^ p - Polynomial.X : Polynomial K).natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
  have h2 : P_as.natDegree = p := by
    unfold P_as
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact h1
    · simp [h1, hp.pos]
  have hdeg : P_as.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at h2; exact hp.ne_zero h2.symm), h2]
    exact_mod_cast hp.ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P_as hdeg
  refine ⟨α, ?_⟩
  have h0 := Polynomial.IsRoot.def.mp hα
  simp only [P_as, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at h0
  exact sub_eq_zero.mp h0

/-- Frobenius descent: over `𝔽̄_p`, every Frobenius-invariant subspace `W ⊆ 𝔽̄_p^h` is defined
over `𝔽_p`. -/
lemma frobenius_invariant_subspace_descent (p h : ℕ) [Fact p.Prime]
    (W : Submodule (AlgebraicClosure (ZMod p)) (Fin h → AlgebraicClosure (ZMod p)))
    (hW : ∀ v ∈ W, frobVec p v ∈ W) :
    ∃ L : Submodule (ZMod p) (Fin h → ZMod p), linearSubspaceExtension p h L = W := by
  classical
  set K := AlgebraicClosure (ZMod p)
  set φ := algebraMap (ZMod p) K
  let mapV : (Fin h → ZMod p) → (Fin h → K) := fun v i => φ (v i)
  let L : Submodule (ZMod p) (Fin h → ZMod p) :=
    { carrier := { v | mapV v ∈ W }
      add_mem' := fun {a b} ha hb => by
        change mapV (a + b) ∈ W
        have : mapV (a + b) = mapV a + mapV b := by ext i; simp [mapV]
        rw [this]; exact W.add_mem ha hb
      zero_mem' := by
        change mapV 0 ∈ W
        have : mapV 0 = 0 := by ext i; simp [mapV]
        rw [this]; exact W.zero_mem
      smul_mem' := fun c v hv => by
        change mapV (c • v) ∈ W
        have : mapV (c • v) = φ c • mapV v := by ext i; simp [mapV]
        rw [this]; exact W.smul_mem _ hv }
  refine ⟨L, le_antisymm ?_ ?_⟩
  · unfold linearSubspaceExtension
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  · let suppCard (v : Fin h → K) : ℕ := (Finset.univ.filter (fun i : Fin h => v i ≠ 0)).card
    suffices hall : ∀ n : ℕ, ∀ v ∈ W, suppCard v ≤ n → v ∈ linearSubspaceExtension p h L by
      intro v hvW
      exact hall (suppCard v) v hvW le_rfl
    intro n
    induction n with
    | zero =>
      intro v _ hcard
      have hv0 : v = 0 := by
        ext i
        by_contra hne
        have hne' : v i ≠ 0 := hne
        have hmem : i ∈ Finset.univ.filter (fun j : Fin h => v j ≠ 0) := by
          simp [hne']
        have hpos : 0 < suppCard v := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [hv0]
      exact (linearSubspaceExtension p h L).zero_mem
    | succ n ih =>
      intro v hvW hcard
      by_cases hv0 : v = 0
      · rw [hv0]; exact (linearSubspaceExtension p h L).zero_mem
      · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin h, v i0 ≠ 0 := Function.ne_iff.mp hv0
        let w : Fin h → K := (v i0)⁻¹ • v
        have hwW : w ∈ W := W.smul_mem _ hvW
        have hwi0 : w i0 = 1 := by simp [w, inv_mul_cancel₀ hi0]
        let w' : Fin h → K := frobVec p w - w
        have hw'W : w' ∈ W := W.sub_mem (hW w hwW) hwW
        have hw'_card : suppCard w' ≤ n := by
          have hss : Finset.univ.filter (fun i : Fin h => w' i ≠ 0) ⊂
              Finset.univ.filter (fun i : Fin h => v i ≠ 0) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i0, by simp [hi0], ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              change w i0 ^ p - w i0 = 0
              rw [hwi0, one_pow, sub_self]
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              intro hvi0
              apply hi
              have hwi : w i = 0 := by simp [w, hvi0]
              have hp : p.Prime := Fact.out
              change w i ^ p - w i = 0
              rw [hwi, zero_pow hp.ne_zero, sub_self]
          have hlt : suppCard w' < suppCard v := Finset.card_lt_card hss
          omega
        have hw'_mem : w' ∈ linearSubspaceExtension p h L := ih w' hw'W hw'_card
        have hex_z : ∃ z ∈ linearSubspaceExtension p h L, frobVec p z - z = w' := by
          have hw'_mem' : w' ∈ Submodule.span K (mapV '' (L : Set (Fin h → ZMod p))) := hw'_mem
          rw [Finsupp.mem_span_image_iff_linearCombination] at hw'_mem'
          obtain ⟨lc, hlc_supp, hlc_eq⟩ := hw'_mem'
          have hterm : ∀ u : Fin h → ZMod p, ∃ α : K, α ^ p - α = lc u :=
            fun u => exists_artin_schreier p (lc u)
          choose α hα using hterm
          let z : Fin h → K := ∑ u ∈ lc.support, α u • mapV u
          have hz_mem : z ∈ linearSubspaceExtension p h L := by
            refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
            exact Submodule.subset_span ⟨u, hlc_supp hu, rfl⟩
          refine ⟨z, hz_mem, ?_⟩
          rw [← hlc_eq]
          ext i
          simp only [frobVec, Pi.sub_apply, z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finsupp.linearCombination_apply, Finsupp.sum]
          rw [finset_sum_pow_char p]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_pow]
          have hup : (mapV u i) ^ p = mapV u i := by
            simp only [mapV, ← map_pow, ZMod.pow_card]
          rw [hup, ← sub_mul, hα u]
        obtain ⟨z, hz_mem, hz_eq⟩ := hex_z
        have hfix : frobVec p (w - z) = w - z := by
          ext i
          have h1 : (w i - z i) ^ p = w i ^ p - z i ^ p := sub_pow_char (w i) (z i)
          have h2 := congrFun hz_eq i
          simp only [frobVec, Pi.sub_apply, w'] at h2 ⊢
          rw [h1]
          linear_combination -h2
        have hex_u : ∃ u : Fin h → ZMod p, mapV u = w - z := by
          have hcoord : ∀ i : Fin h, ∃ a : ZMod p, φ a = (w - z) i := by
            intro i
            have ha_root : ((w - z) i) ^ p - (w - z) i = 0 := by
              have hi := congrFun hfix i
              simp only [frobVec] at hi
              exact sub_eq_zero.mpr hi
            have hroots : ∀ a : ZMod p, ((Polynomial.X ^ p - Polynomial.X : Polynomial K).eval (φ a)) = 0 := by
              intro a
              simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
                ZMod.pow_card, sub_self]
            have hcard_roots : (Finset.univ.image φ).card = p := by
              rw [Finset.card_image_of_injective _ (RingHom.injective φ), Finset.card_univ, ZMod.card]
            have hne_xp : (Polynomial.X ^ p - Polynomial.X : Polynomial K) ≠ 0 := by
              intro h0
              have h1 := congrArg (fun Q => Q.coeff 1) h0
              have hp : p.Prime := Fact.out
              have hne1 : (1 : ℕ) ≠ p := ne_of_lt hp.one_lt
              simp [Polynomial.coeff_X_pow, hne1] at h1
            have hsub : (Finset.univ.image φ).val ⊆ (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots := by
              intro x hx
              rw [Finset.mem_val, Finset.mem_image] at hx
              obtain ⟨a, _, rfl⟩ := hx
              rw [Polynomial.mem_roots hne_xp, Polynomial.IsRoot.def]
              exact hroots a
            have hmem_root : (w - z) i ∈ (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots := by
              rw [Polynomial.mem_roots hne_xp, Polynomial.IsRoot.def]
              simpa using ha_root
            have hle_card : (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots.card ≤
                (Finset.univ.image φ).val.card := by
              have hdeg : (Polynomial.X ^ p - Polynomial.X : Polynomial K).natDegree = p := by
                have hp : p.Prime := Fact.out
                rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
              have hval_card : (Finset.univ.image φ).val.card = p := hcard_roots
              rw [hval_card]
              exact le_trans (Polynomial.card_roots' _) (le_of_eq hdeg)
            have hnodup : (Finset.univ.image φ).val.Nodup := (Finset.univ.image φ).nodup
            have hsub_le : (Finset.univ.image φ).val ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots :=
              (Multiset.le_iff_subset hnodup).mpr hsub
            have heq_ms : (Finset.univ.image φ).val = (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots :=
              Multiset.eq_of_le_of_card_le hsub_le hle_card
            rw [← heq_ms, Finset.mem_val, Finset.mem_image] at hmem_root
            obtain ⟨a, _, ha⟩ := hmem_root
            exact ⟨a, ha⟩
          choose u hu using hcoord
          exact ⟨u, funext hu⟩
        obtain ⟨u, hu_eq⟩ := hex_u
        have hu_mem : u ∈ L := by
          change mapV u ∈ W
          rw [hu_eq]
          have hzW : z ∈ W := by
            have hle : linearSubspaceExtension p h L ≤ W := by
              unfold linearSubspaceExtension
              rw [Submodule.span_le]
              rintro _ ⟨u', hu', rfl⟩
              exact hu'
            exact hle hz_mem
          exact W.sub_mem hwW hzW
        have hwz_mem : w - z ∈ linearSubspaceExtension p h L := by
          rw [← hu_eq]
          exact Submodule.subset_span ⟨u, hu_mem, rfl⟩
        have hw_mem : w ∈ linearSubspaceExtension p h L := by
          have : w = (w - z) + z := by abel
          rw [this]
          exact (linearSubspaceExtension p h L).add_mem hwz_mem hz_mem
        have hv_eq : v = v i0 • w := by
          simp [w, smul_smul, mul_inv_cancel₀ hi0]
        rw [hv_eq]
        exact (linearSubspaceExtension p h L).smul_mem _ hw_mem

end AdditiveFactorization

section MainSerreTheorem

/-- Scaling homomorphism `t_i ↦ u t_i` from `K[t]` to `K[t][u]`. -/
def scalePolyHom (K : Type*) [CommRing K] (h : ℕ) :
    MvPolynomial (Fin h) K →+* Polynomial (MvPolynomial (Fin h) K) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.X * Polynomial.C (MvPolynomial.X i))

lemma coeff_scalePolyHom {K : Type*} [CommRing K] (h : ℕ) (f : MvPolynomial (Fin h) K) (d : ℕ) :
    (scalePolyHom K h f).coeff d = MvPolynomial.homogeneousComponent d f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    have hmon : scalePolyHom K h (MvPolynomial.monomial m a) =
        Polynomial.C (MvPolynomial.monomial m a) * Polynomial.X ^ (m.degree) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      simp only [scalePolyHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        map_pow, MvPolynomial.eval₂Hom_X', mul_pow]
      rw [Finset.prod_mul_distrib]
      have hprodC : (∏ x ∈ m.support, Polynomial.C (MvPolynomial.X x : MvPolynomial (Fin h) K) ^ m x) =
          Polynomial.C (∏ x ∈ m.support, (MvPolynomial.X x : MvPolynomial (Fin h) K) ^ m x) := by
        simp_rw [← map_pow]
        rw [← map_prod]
      rw [hprodC, Finset.prod_pow_eq_pow_sum]
      have hdeg : ∑ x ∈ m.support, m x = m.degree := rfl
      rw [hdeg, map_mul]
      ring
    rw [hmon, Polynomial.coeff_C_mul_X_pow]
    ext n
    by_cases hmd : m.degree = d
    · rw [ite_eq_left hmd.symm, MvPolynomial.coeff_homogeneousComponent]
      by_cases hnd : n.degree = d
      · rw [ite_eq_left hnd]
      · rw [ite_eq_right hnd, MvPolynomial.coeff_monomial]
        split_ifs with hmn
        · subst hmn; exact absurd hmd hnd
        · rfl
    · rw [ite_eq_right (Ne.symm hmd), MvPolynomial.coeff_homogeneousComponent]
      by_cases hnd : n.degree = d
      · rw [ite_eq_left hnd, MvPolynomial.coeff_monomial]
        split_ifs with hmn
        · subst hmn; exact absurd hnd hmd
        · rfl
      · rw [ite_eq_right hnd]; simp
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, map_add, hp, hq]

/-- Scalar-extended total Steenrod homomorphism `K[t] → K[t][u]` sending `t_i ↦ t_i + u t_i^p`. -/
def totalSteenrodExt (K : Type*) [CommRing K] (p h : ℕ) :
    MvPolynomial (Fin h) K →+* Polynomial (MvPolynomial (Fin h) K) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.X i ^ p))

lemma coeff_zero_totalSteenrodExt {K : Type*} [CommRing K] (p h : ℕ)
    (f : MvPolynomial (Fin h) K) :
    (totalSteenrodExt K p h f).coeff 0 = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [totalSteenrodExt]
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.mul_coeff_zero, hq]
    simp [totalSteenrodExt]

lemma totalSteenrodExt_map (p h : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin h) (ZMod p)) :
    totalSteenrodExt (AlgebraicClosure (ZMod p)) p h
        (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f) =
      (totalSteenrod p h f).map (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [totalSteenrodExt, totalSteenrod, Polynomial.map_C]
  | add q₁ q₂ h₁ h₂ =>
    simp [map_add, h₁, h₂]
  | mul_X q i hq =>
    rw [map_mul, map_mul, hq, map_mul, Polynomial.map_mul]
    congr 1
    simp [totalSteenrodExt, totalSteenrod, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, map_pow]

/-- Evaluating a list of linearized steps `linStepList p us` coordinatewise on a vector `x ∈ K^h`. -/
lemma linStepList_eval_mem {K : Type*} [Field K] [IsAlgClosed K] {p h : ℕ}
    (S : Set (Fin h → K))
    (hstep : ∀ y ∈ S, ∀ u : K, (fun i => y i + u * y i ^ p) ∈ S) :
    ∀ (us : List K) (x : Fin h → K), x ∈ S →
      (fun i => (linStepList p us).eval (x i)) ∈ S := by
  intro us
  induction us with
  | nil =>
    intro x hx
    simpa [linStepList] using hx
  | cons u us ih =>
    intro x hx
    have h1 : (fun i => x i + u * x i ^ p) ∈ S := hstep x hx u
    have h2 := ih (fun i => x i + u * x i ^ p) h1
    simpa [linStepList, linStepPoly, Polynomial.eval_comp] using h2

/-- Evaluation commutes with scalar extension `MvPolynomial.map (algebraMap k K)`. -/
lemma aeval_map_algebraMap {k K : Type*} [Field k] [Field K] [Algebra k K] {h : ℕ}
    (v : Fin h → K) (f : MvPolynomial (Fin h) k) :
    MvPolynomial.aeval v (MvPolynomial.map (algebraMap k K) f) = MvPolynomial.aeval v f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q i hq => simp [map_mul, hq]

/-- Evaluation at `0` equals the constant coefficient. -/
lemma aeval_zero_eq_coeff_zero {k K : Type*} [Field k] [Field K] [Algebra k K] {h : ℕ}
    (f : MvPolynomial (Fin h) k) :
    MvPolynomial.aeval (0 : Fin h → K) f = algebraMap k K (f.coeff 0) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q i _ =>
    rw [map_mul, aeval_X, Pi.zero_apply, mul_zero]
    have h0 : (q * MvPolynomial.X i).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_mul_X']
      simp
    rw [h0, map_zero]

/-- **Theorem 14.1(b) (Elementary Serre height formula).**
For any odd prime `p`, any `h ≥ 1`, and any proper homogeneous `𝒜_p`-invariant ideal
`I ⊂ 𝔽_p[t_1, …, t_h]` (with `𝒫^1(t_i) = t_i^p` and `𝒫^k(t_i) = 0` for `k ≥ 2`),
`ht(I) = h - max { dim_{𝔽_p}(L) : L ⊆ 𝔽_p^h linear, f|_{L ⊗ 𝔽̄_p} ≡ 0 ∀ f ∈ I }`. -/
theorem serre_height_formula (p h : ℕ) [Fact p.Prime] (_hp_odd : p ≠ 2)
    (I : Ideal (MvPolynomial (Fin h) (ZMod p)))
    (hI_proper : I ≠ ⊤)
    (hI_hom : IsHomogeneousIdeal I)
    (hI_inv : IsSteenrodInvariant p h I) :
    I.height = ((h - serreMaxLinearDim p h I : ℕ) : ℕ∞) := by
  classical
  set k := ZMod p
  set K := AlgebraicClosure k
  set ι : MvPolynomial (Fin h) k →+* MvPolynomial (Fin h) K :=
    MvPolynomial.map (algebraMap k K)
  set I_K : Ideal (MvPolynomial (Fin h) K) := I.map ι
  -- 1. Every polynomial in a proper homogeneous ideal vanishes at 0
  have hzero_I : ∀ f ∈ I, MvPolynomial.aeval (0 : Fin h → K) f = 0 := by
    intro f hf
    have h0_mem : MvPolynomial.homogeneousComponent 0 f ∈ I := hI_hom f hf 0
    have h0_eq : MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (f.coeff 0) := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · have hdeg : m.degree ≠ 0 := by
          intro hd
          apply hm
          ext i
          by_cases hmi : m i = 0
          · exact hmi
          · have hle : m i ≤ m.degree :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmi)
            omega
        simp [hm, hdeg]
    have hc0 : f.coeff 0 = 0 := by
      by_contra hne
      rw [h0_eq] at h0_mem
      have h1 : (1 : MvPolynomial (Fin h) k) ∈ I := by
        have := I.mul_mem_left (MvPolynomial.C (f.coeff 0)⁻¹) h0_mem
        simpa [← map_mul, inv_mul_cancel₀ hne] using this
      exact hI_proper (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
    rw [aeval_zero_eq_coeff_zero, hc0, map_zero]
  -- 2. The set of vanishing `𝔽_p`-subspace dimensions is nonempty and bounded by `h`
  let Dset : Set ℕ := { d : ℕ | ∃ L : Submodule k (Fin h → k),
    Module.finrank k L = d ∧
    ∀ f ∈ I, ∀ v ∈ linearSubspaceExtension p h L, MvPolynomial.aeval v f = 0 }
  have hDset_nonempty : Dset.Nonempty := by
    refine ⟨0, ⊥, by simp, fun f hf v hv => ?_⟩
    have hv0 : v = 0 := by
      have hbot : linearSubspaceExtension p h ⊥ = ⊥ := by
        unfold linearSubspaceExtension
        rw [Submodule.span_eq_bot]
        rintro _ ⟨u, hu, rfl⟩
        have hu0 : u = 0 := hu
        ext i; simp [hu0]
      rw [hbot] at hv
      exact hv
    rw [hv0]
    exact hzero_I f hf
  have hDset_bdd : BddAbove Dset := by
    refine ⟨h, ?_⟩
    rintro d ⟨L, rfl, _⟩
    have := Submodule.finrank_le L
    simpa [Module.finrank_fin_fun] using this
  have hdmax_mem : serreMaxLinearDim p h I ∈ Dset :=
    Nat.sSup_mem hDset_nonempty hDset_bdd
  -- 3. `I_K` vanishes at 0, hence `I_K ≠ ⊤`
  have hI_K_ne_top : I_K ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin h) K) ∈ I_K := htop ▸ Submodule.mem_top
    have hvan : ∀ g ∈ I_K, MvPolynomial.aeval (0 : Fin h → K) g = 0 := by
      intro g hg
      have hle : I_K ≤ MvPolynomial.vanishingIdeal K ({0} : Set (Fin h → K)) := by
        rw [Ideal.map_le_iff_le_comap]
        intro f hf v hv
        rw [Set.mem_singleton_iff.mp hv]
        change MvPolynomial.aeval (0 : Fin h → K) (ι f) = 0
        rw [aeval_map_algebraMap]
        exact hzero_I f hf
      exact hle hg 0 rfl
    have := hvan 1 h1
    simp at this
  -- 4. Easy direction: `I.height ≤ h - d_max`
  have h_le : I.height ≤ ((h - serreMaxLinearDim p h I : ℕ) : ℕ∞) := by
    obtain ⟨L0, hL0_dim, hL0_van⟩ := hdmax_mem
    have hle_ideal : I_K ≤ MvPolynomial.vanishingIdeal K (linearSubspaceExtension p h L0 : Set (Fin h → K)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf v hv
      change MvPolynomial.aeval v (ι f) = 0
      rw [aeval_map_algebraMap]
      exact hL0_van f hf v hv
    have hht := (vanishingIdeal_submodule_isPrime_and_height (linearSubspaceExtension p h L0)).2
    rw [← height_map_algebraicClosure p h I]
    calc I_K.height ≤ (MvPolynomial.vanishingIdeal K (linearSubspaceExtension p h L0 : Set (Fin h → K))).height :=
          Ideal.height_mono hle_ideal
      _ = ((h - Module.finrank K (linearSubspaceExtension p h L0) : ℕ) : ℕ∞) := hht
      _ = ((h - serreMaxLinearDim p h I : ℕ) : ℕ∞) := by
          rw [linearSubspaceExtension_finrank p h L0, hL0_dim]
  -- 5. Hard direction: pick a minimal prime `P` of `I_K` with `P.height = I_K.height`
  have h_ge : ((h - serreMaxLinearDim p h I : ℕ) : ℕ∞) ≤ I.height := by
    have hfin : I_K.height ≠ ⊤ := Ideal.height_ne_top hI_K_ne_top
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hfin
    have hIn : I_K.height = n := hn
    obtain ⟨Q, hQprime, hIQ, hQht⟩ := Ideal.exists_isPrime_height_eq hIn
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hIQ
    have hPprime : P.IsPrime := hPmin.1.1
    have hPht : P.height = I_K.height := by
      apply le_antisymm
      · rw [hIn, ← hQht]; exact Ideal.height_mono hPQ
      · exact Ideal.height_mono hPmin.1.2
    -- Auxiliary prime ideal `P[u]` in `K[t][u]`
    let Pu : Ideal (Polynomial (MvPolynomial (Fin h) K)) :=
      RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk P))
    have hPu_prime : Pu.IsPrime := RingHom.ker_isPrime _
    have hmem_Pu : ∀ g : Polynomial (MvPolynomial (Fin h) K), g ∈ Pu ↔ ∀ d : ℕ, g.coeff d ∈ P := by
      intro g
      rw [RingHom.mem_ker]
      constructor
      · intro hg d
        have hd := congrArg (fun F => F.coeff d) hg
        change (g.map (Ideal.Quotient.mk P)).coeff d = 0 at hd
        rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hd
        exact hd
      · intro hd
        ext d
        change (g.map (Ideal.Quotient.mk P)).coeff d = 0
        rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
        exact hd d
    -- 5a. `P` is homogeneous
    have hP_hom : IsHomogeneousIdeal P := by
      let P' := Pu.comap (scalePolyHom K h)
      have hP'_prime : P'.IsPrime := hPu_prime.comap (scalePolyHom K h)
      have hI_le_P' : I_K ≤ P' := by
        rw [Ideal.map_le_iff_le_comap]
        intro f hf
        change scalePolyHom K h (ι f) ∈ Pu
        rw [hmem_Pu]
        intro d
        rw [coeff_scalePolyHom]
        have hcomm : MvPolynomial.homogeneousComponent d (ι f) = ι (MvPolynomial.homogeneousComponent d f) := by
          ext m
          simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map, ι]
          split_ifs <;> simp
        rw [hcomm]
        exact hPmin.1.2 (Ideal.mem_map_of_mem ι (hI_hom f hf d))
      have hP'_le_P : P' ≤ P := by
        intro f hf
        have hcoeff : ∀ d, MvPolynomial.homogeneousComponent d f ∈ P := by
          intro d
          have := (hmem_Pu _).mp hf d
          rwa [coeff_scalePolyHom] at this
        rw [← MvPolynomial.sum_homogeneousComponent f]
        exact Submodule.sum_mem P fun d _ => hcoeff d
      have hP'_eq : P' = P := le_antisymm hP'_le_P (hPmin.2 ⟨hP'_prime, hI_le_P'⟩ hP'_le_P)
      intro f hf d
      have hf' : f ∈ P' := by rwa [hP'_eq]
      have := (hmem_Pu _).mp hf' d
      rwa [coeff_scalePolyHom] at this
    -- Cone property of `zeroLocus K P`
    have hcone : ∀ x ∈ MvPolynomial.zeroLocus K P, ∀ c : K, c • x ∈ MvPolynomial.zeroLocus K P := by
      intro x hx c f hf
      rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
      apply Finset.sum_eq_zero
      intro d _
      have hd_hom := MvPolynomial.homogeneousComponent_isHomogeneous d f
      have hscale : MvPolynomial.aeval (c • x) (MvPolynomial.homogeneousComponent d f) =
          c ^ d * MvPolynomial.aeval x (MvPolynomial.homogeneousComponent d f) := by
        simpa [MvPolynomial.aeval_def] using hd_hom.eval_smul c x
      rw [hscale, hx _ (hP_hom f hf d), mul_zero]
    -- 5b. `P` is `𝒫_u`-invariant
    have hP_step : ∀ x ∈ MvPolynomial.zeroLocus K P, ∀ u : K,
        (fun i => x i + u * x i ^ p) ∈ MvPolynomial.zeroLocus K P := by
      let P'' := Pu.comap (totalSteenrodExt K p h)
      have hP''_prime : P''.IsPrime := hPu_prime.comap (totalSteenrodExt K p h)
      have hI_le_P'' : I_K ≤ P'' := by
        rw [Ideal.map_le_iff_le_comap]
        intro f hf
        change totalSteenrodExt K p h (ι f) ∈ Pu
        rw [hmem_Pu]
        intro d
        rw [totalSteenrodExt_map, Polynomial.coeff_map]
        exact hPmin.1.2 (Ideal.mem_map_of_mem ι (hI_inv f hf d))
      have hP''_le_P : P'' ≤ P := by
        intro f hf
        have := (hmem_Pu _).mp hf 0
        rwa [coeff_zero_totalSteenrodExt] at this
      have hP''_eq : P'' = P := le_antisymm hP''_le_P (hPmin.2 ⟨hP''_prime, hI_le_P''⟩ hP''_le_P)
      intro x hx u f hf
      have hf'' : totalSteenrodExt K p h f ∈ Pu := by
        change f ∈ P''
        rwa [hP''_eq]
      have hcoeffs : ∀ d, (totalSteenrodExt K p h f).coeff d ∈ P := (hmem_Pu _).mp hf''
      have heval_comm : ∀ g : MvPolynomial (Fin h) K,
          ((totalSteenrodExt K p h g).map (MvPolynomial.aeval x).toRingHom).eval u =
            MvPolynomial.aeval (fun i => x i + u * x i ^ p) g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a =>
          simp [totalSteenrodExt, Polynomial.map_C]
        | add q₁ q₂ h₁ h₂ =>
          rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, h₁, h₂]
        | mul_X q i hq =>
          rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hq]
          congr 1
          simp [totalSteenrodExt, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_X, map_pow]
      rw [← heval_comm f]
      have hmap0 : (totalSteenrodExt K p h f).map (MvPolynomial.aeval x).toRingHom = 0 := by
        ext d
        rw [Polynomial.coeff_map, Polynomial.coeff_zero]
        exact hx _ (hcoeffs d)
      rw [hmap0, Polynomial.eval_zero]
    -- 5c. Every `x ∈ zeroLocus K P` lies in `W_x ⊆ zeroLocus K P` with `W_x` Frobenius-invariant
    have horbit_sub : ∀ x ∈ MvPolynomial.zeroLocus K P,
        ∃ L : Submodule k (Fin h → k),
          x ∈ linearSubspaceExtension p h L ∧
          (linearSubspaceExtension p h L : Set (Fin h → K)) ⊆ MvPolynomial.zeroLocus K P := by
      intro x hx
      let Wx : Submodule K (Fin h → K) :=
        Submodule.span K (Set.range (fun n : ℕ => (frobVec p)^[n] x))
      have hx_in_Wx : x ∈ Wx := Submodule.subset_span ⟨0, rfl⟩
      have hWx_frob : ∀ v ∈ Wx, frobVec p v ∈ Wx := by
        intro v hv
        unfold Wx at hv ⊢
        refine Submodule.span_induction (p := fun y _ => frobVec p y ∈
          Submodule.span K (Set.range (fun n : ℕ => (frobVec p)^[n] x))) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨n, rfl⟩
          exact Submodule.subset_span ⟨n + 1, by dsimp only; rw [Function.iterate_succ_apply']⟩
        · have hp : p.Prime := Fact.out
          have h0 : frobVec p (0 : Fin h → K) = 0 := by ext i; simp [frobVec, zero_pow hp.ne_zero]
          rw [h0]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          have hadd : frobVec p (a + b) = frobVec p a + frobVec p b := by
            ext i; simp [frobVec, add_pow_char]
          rw [hadd]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          have hsmul : frobVec p (c • a) = c ^ p • frobVec p a := by
            ext i; simp [frobVec, mul_pow]
          rw [hsmul]; exact Submodule.smul_mem _ _ ha
      have hWx_sub : (Wx : Set (Fin h → K)) ⊆ MvPolynomial.zeroLocus K P := by
        by_cases hx0 : x = 0
        · subst hx0
          have hWx0 : Wx = ⊥ := by
            unfold Wx
            rw [Submodule.span_eq_bot]
            rintro _ ⟨n, rfl⟩
            induction n with
            | zero => rfl
            | succ n ih =>
              dsimp only at ih ⊢
              rw [Function.iterate_succ_apply', ih]
              have hp : p.Prime := Fact.out
              ext i; simp [frobVec, zero_pow hp.ne_zero]
          intro v hv
          have hv0 : v = 0 := by rw [SetLike.mem_coe, hWx0] at hv; exact hv
          rw [hv0]; exact hx
        · let spans (m : ℕ) : Submodule K (Fin h → K) :=
            Submodule.span K (Set.range (fun j : Fin (m + 1) => (frobVec p)^[j.val] x))
          have hex_m : ∃ m : ℕ, (frobVec p)^[m + 1] x ∈ spans m := by
            by_contra hno
            push Not at hno
            have hstrict : ∀ m : ℕ, m + 1 ≤ Module.finrank K (spans m) := by
              intro m
              induction m with
              | zero =>
                have hne : spans 0 ≠ ⊥ := by
                  intro hbot
                  have hx_in : x ∈ spans 0 := Submodule.subset_span ⟨0, rfl⟩
                  rw [hbot] at hx_in
                  exact hx0 hx_in
                have hpos : 0 < Module.finrank K (spans 0) :=
                  Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
                omega
              | succ m ihm =>
                have hle : spans m < spans (m + 1) := by
                  refine lt_of_le_of_ne ?_ ?_
                  · unfold spans
                    rw [Submodule.span_le]
                    rintro _ ⟨j, rfl⟩
                    exact Submodule.subset_span ⟨j.castSucc, rfl⟩
                  · intro hEq
                    have hmem : (frobVec p)^[m + 1] x ∈ spans (m + 1) :=
                      Submodule.subset_span ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, rfl⟩
                    rw [← hEq] at hmem
                    exact hno m hmem
                have hlt := Submodule.finrank_lt_finrank_of_lt hle
                omega
            have hbound : Module.finrank K (spans h) ≤ h := by
              have := Submodule.finrank_le (spans h)
              simpa [Module.finrank_fin_fun] using this
            have := hstrict h
            omega
          obtain ⟨m, hm_mem⟩ := hex_m
          have hspans_frob : ∀ v ∈ spans m, frobVec p v ∈ spans m := by
            intro v hv
            unfold spans at hv ⊢
            refine Submodule.span_induction (p := fun y _ => frobVec p y ∈ spans m) ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨j, rfl⟩
              have hiter : frobVec p ((frobVec p)^[j.val] x) = (frobVec p)^[j.val + 1] x :=
                (Function.iterate_succ_apply' (frobVec p) j.val x).symm
              rw [hiter]
              by_cases hlt : j.val + 1 < m + 1
              · exact Submodule.subset_span ⟨⟨j.val + 1, hlt⟩, rfl⟩
              · have heq : j.val + 1 = m + 1 := by omega
                rw [heq]
                exact hm_mem
            · have hp : p.Prime := Fact.out
              have h0 : frobVec p (0 : Fin h → K) = 0 := by ext i; simp [frobVec, zero_pow hp.ne_zero]
              rw [h0]; exact Submodule.zero_mem _
            · intro a b _ _ ha hb
              have hadd : frobVec p (a + b) = frobVec p a + frobVec p b := by
                ext i; simp [frobVec, add_pow_char]
              rw [hadd]; exact Submodule.add_mem _ ha hb
            · intro c a _ ha
              have hsmul : frobVec p (c • a) = c ^ p • frobVec p a := by
                ext i; simp [frobVec, mul_pow]
              rw [hsmul]; exact Submodule.smul_mem _ _ ha
          have hWx_eq_spans : Wx = spans m := by
            apply le_antisymm
            · unfold Wx
              rw [Submodule.span_le]
              rintro _ ⟨n, rfl⟩
              induction n with
              | zero => exact Submodule.subset_span ⟨0, rfl⟩
              | succ n ihn =>
                dsimp only at ihn ⊢
                rw [Function.iterate_succ_apply']
                exact hspans_frob _ ihn
            · unfold spans Wx
              rw [Submodule.span_le]
              rintro _ ⟨j, rfl⟩
              exact Submodule.subset_span ⟨j.val, rfl⟩
          intro v hv
          rw [SetLike.mem_coe, hWx_eq_spans] at hv
          unfold spans at hv
          rw [Submodule.mem_span_range_iff_exists_fun] at hv
          obtain ⟨c0, hc0_eq⟩ := hv
          rw [← hc0_eq]
          intro f hf
          let linF : Fin h → MvPolynomial (Fin (m + 1)) K :=
            fun i => ∑ j : Fin (m + 1), MvPolynomial.C (((frobVec p)^[j.val] x) i) * MvPolynomial.X j
          let g : MvPolynomial (Fin (m + 1)) K := MvPolynomial.aeval linF f
          have heval_g : ∀ (c : Fin (m + 1) → K) (q : MvPolynomial (Fin h) K),
              MvPolynomial.eval c (MvPolynomial.aeval linF q) =
                MvPolynomial.aeval (∑ j : Fin (m + 1), c j • (frobVec p)^[j.val] x) q := by
            intro c q
            induction q using MvPolynomial.induction_on with
            | C a => simp
            | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | mul_X q i hq =>
              rw [map_mul, map_mul, map_mul, hq]
              congr 1
              simp [linF, Finset.sum_apply, mul_comm]
          rw [← heval_g c0 f]
          suffices hg0 : g = 0 by rw [show MvPolynomial.aeval linF f = g from rfl, hg0, map_zero]
          have hprod0 : MvPolynomial.X 0 * MvPolynomial.X ⟨m, Nat.lt_succ_self m⟩ * g = 0 := by
            apply mvPoly_eq_zero_of_forall_eval_eq_zero
            intro c
            simp only [map_mul, MvPolynomial.eval_X]
            by_cases hc0 : c 0 = 0
            · simp [hc0]
            by_cases hcm : c ⟨m, Nat.lt_succ_self m⟩ = 0
            · simp [hcm]
            change c 0 * c ⟨m, Nat.lt_succ_self m⟩ * MvPolynomial.eval c (MvPolynomial.aeval linF f) = 0
            rw [heval_g c f]
            let c' : Fin (m + 1) → K := fun j => (c 0)⁻¹ * c j
            have hc'0 : c' 0 = 1 := inv_mul_cancel₀ hc0
            have hc'm : c' ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hcm
            obtain ⟨us, _, hus_eq⟩ := additive_poly_factorization p m c' hc'0 hc'm
            have hstep_mem := linStepList_eval_mem (MvPolynomial.zeroLocus K P) hP_step us x hx
            have hvec_eq : (fun i => (linStepList p us).eval (x i)) =
                ∑ j : Fin (m + 1), c' j • (frobVec p)^[j.val] x := by
              ext i
              rw [hus_eq]
              change (Polynomial.evalRingHom (x i))
                (∑ j : Fin (m + 1), Polynomial.C (c' j) * Polynomial.X ^ (p ^ j.val)) = _
              rw [map_sum]
              simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hfrob_pow : ∀ n : ℕ, ((frobVec p)^[n] x) i = (x i) ^ (p ^ n) := by
                intro n
                induction n with
                | zero => simp
                | succ n ihn =>
                  rw [Function.iterate_succ_apply', frobVec, ihn, ← pow_mul, ← pow_succ]
              rw [hfrob_pow j.val]
            rw [hvec_eq] at hstep_mem
            have hscaled := hcone _ hstep_mem (c 0)
            have hscale_eq : c 0 • (∑ j : Fin (m + 1), c' j • (frobVec p)^[j.val] x) =
                ∑ j : Fin (m + 1), c j • (frobVec p)^[j.val] x := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [c', smul_smul, mul_inv_cancel_left₀ hc0]
            rw [hscale_eq] at hscaled
            rw [hscaled f hf, mul_zero]
          have hX0_ne : (MvPolynomial.X 0 * MvPolynomial.X ⟨m, Nat.lt_succ_self m⟩ :
              MvPolynomial (Fin (m + 1)) K) ≠ 0 :=
            mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
          exact (mul_eq_zero.mp hprod0).resolve_left hX0_ne
      obtain ⟨L, hLWx⟩ := frobenius_invariant_subspace_descent p h Wx hWx_frob
      exact ⟨L, hLWx.symm ▸ hx_in_Wx, hLWx.symm ▸ hWx_sub⟩
    -- 5d. Finite union of `𝔽_p`-subspaces and Nullstellensatz
    let S_sub : Finset (Submodule k (Fin h → k)) :=
      Finset.univ.filter (fun L =>
        (linearSubspaceExtension p h L : Set (Fin h → K)) ⊆ MvPolynomial.zeroLocus K P)
    have hUnion : MvPolynomial.zeroLocus K P =
        ⋃ L ∈ S_sub, (linearSubspaceExtension p h L : Set (Fin h → K)) := by
      ext x
      simp only [Set.mem_iUnion, S_sub, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop]
      constructor
      · intro hx
        obtain ⟨L, hxL, hLsub⟩ := horbit_sub x hx
        exact ⟨L, hLsub, hxL⟩
      · rintro ⟨L, hLsub, hxL⟩
        exact hLsub hxL
    have hprod_le_P : (∏ L ∈ S_sub,
        MvPolynomial.vanishingIdeal K (linearSubspaceExtension p h L : Set (Fin h → K))) ≤ P := by
      have hinf_eq : P = ⨅ L ∈ S_sub,
          MvPolynomial.vanishingIdeal K (linearSubspaceExtension p h L : Set (Fin h → K)) := by
        rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P, hUnion]
        ext f
        simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_iUnion, exists_prop,
          Submodule.mem_iInf]
        constructor
        · intro hf L hL v hv
          exact hf v ⟨L, hL, hv⟩
        · rintro hf v ⟨L, hL, hv⟩
          exact hf L hL v hv
      rw [hinf_eq]
      exact le_iInf fun L => le_iInf fun hL => Ideal.prod_le_inf.trans (Finset.inf_le hL)
    obtain ⟨L, hL_mem, hIL_le_P⟩ :=
      (Ideal.IsPrime.prod_le hPprime).mp hprod_le_P
    have hL_sub : (linearSubspaceExtension p h L : Set (Fin h → K)) ⊆ MvPolynomial.zeroLocus K P :=
      (Finset.mem_filter.mp hL_mem).2
    have hP_le_IL : P ≤ MvPolynomial.vanishingIdeal K (linearSubspaceExtension p h L : Set (Fin h → K)) :=
      MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.mp hL_sub
    have hP_eq : P = MvPolynomial.vanishingIdeal K (linearSubspaceExtension p h L : Set (Fin h → K)) :=
      le_antisymm hP_le_IL hIL_le_P
    have hL_in_Dset : Module.finrank k L ∈ Dset := by
      refine ⟨L, rfl, fun f hf v hv => ?_⟩
      have hf_in_P : ι f ∈ P := hPmin.1.2 (Ideal.mem_map_of_mem ι hf)
      have h0 : MvPolynomial.aeval v (ι f) = 0 := hL_sub hv (ι f) hf_in_P
      rwa [← aeval_map_algebraMap v f]
    have hdim_le : Module.finrank k L ≤ serreMaxLinearDim p h I :=
      le_csSup hDset_bdd hL_in_Dset
    have hsub_le : h - serreMaxLinearDim p h I ≤ h - Module.finrank k L :=
      Nat.sub_le_sub_left hdim_le h
    have hht_IL := (vanishingIdeal_submodule_isPrime_and_height (linearSubspaceExtension p h L)).2
    rw [← height_map_algebraicClosure p h I, ← hPht, hP_eq, hht_IL,
        linearSubspaceExtension_finrank p h L]
    exact_mod_cast hsub_le
  exact le_antisymm h_le h_ge

/-! ## Concrete Non-Vacuous Witnesses for Theorem 14.1(b) -/

/-- Witness 1: The zero ideal `⊥ ⊂ 𝔽_p[t_1, …, t_h]` satisfies all hypotheses of
Theorem 14.1(b), with `serreMaxLinearDim = h` and `height = 0`. -/
theorem serre_witness_bot (p h : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) :
    (⊥ : Ideal (MvPolynomial (Fin h) (ZMod p))) ≠ ⊤ ∧
    IsHomogeneousIdeal (⊥ : Ideal (MvPolynomial (Fin h) (ZMod p))) ∧
    IsSteenrodInvariant p h (⊥ : Ideal (MvPolynomial (Fin h) (ZMod p))) ∧
    serreMaxLinearDim p h (⊥ : Ideal (MvPolynomial (Fin h) (ZMod p))) = h := by
  refine ⟨bot_ne_top, ?_, ?_, ?_⟩
  · intro f hf n
    rw [Ideal.mem_bot.mp hf, map_zero]
    exact Ideal.zero_mem _
  · intro f hf k
    rw [Ideal.mem_bot.mp hf]
    simp [steenrodPower]
  · have hEq := serre_height_formula p h hp_odd ⊥ bot_ne_top
      (fun f hf n => by rw [Ideal.mem_bot.mp hf, map_zero]; exact Ideal.zero_mem _)
      (fun f hf k => by rw [Ideal.mem_bot.mp hf]; simp [steenrodPower])
    rw [Ideal.height_bot] at hEq
    have hzero : h - serreMaxLinearDim p h ⊥ = 0 := by exact_mod_cast hEq.symm
    have hle : serreMaxLinearDim p h ⊥ ≤ h := by
      apply csSup_le
      · refine ⟨0, ⊥, by simp, fun f hf _ _ => by rw [Ideal.mem_bot.mp hf, map_zero]⟩
      · rintro d ⟨L, rfl, _⟩
        have := Submodule.finrank_le L
        simpa [Module.finrank_fin_fun] using this
    omega

/-- Witness 2: For any `d ≤ h`, the coordinate ideal `I = (t_d, …, t_{h-1}) ⊂ 𝔽_p[t_1, …, t_h]`
is a nontrivial proper homogeneous `𝒜_p`-invariant ideal with `ht(I) = h - d` and
`serreMaxLinearDim p h I = d`. -/
theorem serre_witness_coordIdeal (p h d : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (hd : d ≤ h) :
    coordIdeal (ZMod p) h d ≠ ⊤ ∧
    IsHomogeneousIdeal (coordIdeal (ZMod p) h d) ∧
    IsSteenrodInvariant p h (coordIdeal (ZMod p) h d) ∧
    serreMaxLinearDim p h (coordIdeal (ZMod p) h d) = d := by
  have hne : coordIdeal (ZMod p) h d ≠ ⊤ := (coordIdeal_isPrime (K := ZMod p) h d).ne_top
  have hhom : IsHomogeneousIdeal (coordIdeal (ZMod p) h d) := by
    let Pu : Ideal (Polynomial (MvPolynomial (Fin h) (ZMod p))) :=
      RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (coordIdeal (ZMod p) h d)))
    have hle : coordIdeal (ZMod p) h d ≤ Pu.comap (scalePolyHom (ZMod p) h) := by
      rw [coordIdeal, Ideal.span_le]
      rintro _ ⟨⟨i, hi⟩, -, rfl⟩
      change scalePolyHom (ZMod p) h (MvPolynomial.X i) ∈ Pu
      rw [RingHom.mem_ker]
      ext n
      change ((scalePolyHom (ZMod p) h (MvPolynomial.X i)).map
        (Ideal.Quotient.mk (coordIdeal (ZMod p) h d))).coeff n = 0
      rw [Polynomial.coeff_map, coeff_scalePolyHom, Ideal.Quotient.eq_zero_iff_mem]
      by_cases hn : n = 1
      · subst hn
        have h1 : MvPolynomial.homogeneousComponent 1 (MvPolynomial.X i : MvPolynomial (Fin h) (ZMod p)) =
            MvPolynomial.X i := by
          ext m
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_X]
          split_ifs with hdeg hm hm
          · rfl
          · rfl
          · subst hm; exact absurd (by simp) hdeg
          · rfl
        rw [h1]
        exact Ideal.subset_span ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
      · have h0 : MvPolynomial.homogeneousComponent n (MvPolynomial.X i : MvPolynomial (Fin h) (ZMod p)) = 0 := by
          ext m
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_X]
          split_ifs with hdeg hm
          · subst hm; exact absurd (by simpa using hdeg.symm) hn
          · simp
          · simp
        rw [h0]
        exact Ideal.zero_mem _
    intro f hf n
    have hfPu : scalePolyHom (ZMod p) h f ∈ Pu := hle hf
    rw [RingHom.mem_ker] at hfPu
    have hn := congrArg (fun F => F.coeff n) hfPu
    change ((scalePolyHom (ZMod p) h f).map (Ideal.Quotient.mk (coordIdeal (ZMod p) h d))).coeff n = 0 at hn
    rw [Polynomial.coeff_map, coeff_scalePolyHom, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact hn
  have hinv : IsSteenrodInvariant p h (coordIdeal (ZMod p) h d) := by
    intro f hf k
    let Pu : Ideal (Polynomial (MvPolynomial (Fin h) (ZMod p))) :=
      RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (coordIdeal (ZMod p) h d)))
    have hle : coordIdeal (ZMod p) h d ≤ Pu.comap (totalSteenrod p h) := by
      rw [coordIdeal, Ideal.span_le]
      rintro _ ⟨⟨i, hi⟩, -, rfl⟩
      change totalSteenrod p h (MvPolynomial.X i) ∈ Pu
      rw [RingHom.mem_ker]
      ext n
      change ((totalSteenrod p h (MvPolynomial.X i)).map
        (Ideal.Quotient.mk (coordIdeal (ZMod p) h d))).coeff n = 0
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      have hXi : (MvPolynomial.X i : MvPolynomial (Fin h) (ZMod p)) ∈ coordIdeal (ZMod p) h d :=
        Ideal.subset_span ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
      have hXip : (MvPolynomial.X i ^ p : MvPolynomial (Fin h) (ZMod p)) ∈ coordIdeal (ZMod p) h d :=
        Ideal.pow_mem_of_mem _ hXi p (Fact.out : p.Prime).pos
      have hXeq : totalSteenrod p h (MvPolynomial.X i) =
          Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.X i ^ p) := by
        simp [totalSteenrod]
      rw [hXeq, Polynomial.coeff_add]
      cases n with
      | zero =>
        rw [Polynomial.coeff_C, ite_eq_left rfl, Polynomial.coeff_X_mul_zero, add_zero]
        exact hXi
      | succ m =>
        rw [Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero m), zero_add, Polynomial.coeff_X_mul]
        cases m with
        | zero =>
          rw [Polynomial.coeff_C, ite_eq_left rfl]
          exact hXip
        | succ m' =>
          rw [Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero m')]
          exact Ideal.zero_mem _
    have hfPu : totalSteenrod p h f ∈ Pu := hle hf
    rw [RingHom.mem_ker] at hfPu
    have hk := congrArg (fun F => F.coeff k) hfPu
    change ((totalSteenrod p h f).map (Ideal.Quotient.mk (coordIdeal (ZMod p) h d))).coeff k = 0 at hk
    rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hk
    exact hk
  refine ⟨hne, hhom, hinv, ?_⟩
  have hEq := serre_height_formula p h hp_odd (coordIdeal (ZMod p) h d) hne hhom hinv
  rw [coordIdeal_height h d hd] at hEq
  have hnat : h - d = h - serreMaxLinearDim p h (coordIdeal (ZMod p) h d) := by exact_mod_cast hEq
  have hle : serreMaxLinearDim p h (coordIdeal (ZMod p) h d) ≤ h := by
    apply csSup_le
    · refine ⟨0, ⊥, by simp, fun f hf v hv => ?_⟩
      have hbot : linearSubspaceExtension p h ⊥ = ⊥ := by
        unfold linearSubspaceExtension
        rw [Submodule.span_eq_bot]
        rintro _ ⟨u, hu, rfl⟩
        have hu0 : u = 0 := hu
        ext i; simp [hu0]
      rw [hbot] at hv
      have hv0 : v = 0 := hv
      rw [hv0]
      have hvan : coordIdeal (ZMod p) h d ≤
          MvPolynomial.vanishingIdeal (ZMod p) ({0} : Set (Fin h → AlgebraicClosure (ZMod p))) := by
        rw [coordIdeal, Ideal.span_le]
        rintro _ ⟨⟨i, hi⟩, -, rfl⟩ w hw
        rw [Set.mem_singleton_iff.mp hw]
        simp
      exact hvan hf 0 rfl
    · rintro d' ⟨L, rfl, _⟩
      have := Submodule.finrank_le L
      simpa [Module.finrank_fin_fun] using this
  omega

end MainSerreTheorem

end CarlssonChow
