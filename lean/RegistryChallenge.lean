-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

@[expose] public section
noncomputable section

universe u

namespace CarlssonChow

/-! # Standalone Challenge Statements

This file contains all shared definitions (verbatim from `CarlssonChow/Defs.lean`) and the
14 compared theorem statements corresponding to Theorem 9.1(a)–(b), Lemma 12.1, Theorem 14.1(b),
Lemma 15.1, Theorem 15.2, and Remark 15.3 of the paper (version 1).

Note on hypotheses:
- All 13 statements other than `univ_fact_graded_ufd_and_ci` assume only the stated hypotheses
  of the corresponding paper results (with no external theorem hypotheses).
- `univ_fact_graded_ufd_and_ci` takes Grothendieck's parafactoriality conclusion
  (`UniqueFactorizationMonoid A_loc` for the localization at the irrelevant maximal ideal `m₀`,
  cited in Section 9 of the paper as SGA 2, Exp. XI, Cor. 3.14) as an explicit typed hypothesis.
-/

/-! ## Core Definitions (matching `CarlssonChow/Defs.lean`) -/

/-- The total Steenrod reduced power ring homomorphism
`𝒫_u : 𝔽_p[t_1, …, t_h] → 𝔽_p[t_1, …, t_h][u]` sending `t_i ↦ t_i + u t_i^p`
(so `𝒫^0(t_i) = t_i`, `𝒫^1(t_i) = t_i^p`, and `𝒫^k(t_i) = 0` for `k ≥ 2`,
extended to all polynomials by the Cartan formula). -/
def totalSteenrod (p h : ℕ) :
    MvPolynomial (Fin h) (ZMod p) →+* Polynomial (MvPolynomial (Fin h) (ZMod p)) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.X i ^ p))

/-- The `k`-th Steenrod reduced power `𝒫^k` on `𝔽_p[t_1, …, t_h]`. -/
def steenrodPower (p h k : ℕ) (f : MvPolynomial (Fin h) (ZMod p)) :
    MvPolynomial (Fin h) (ZMod p) :=
  (totalSteenrod p h f).coeff k

/-- An ideal `I ⊆ 𝔽_p[t_1, …, t_h]` is `𝒜_p`-invariant if `𝒫^k(f) ∈ I` for all `f ∈ I` and `k`. -/
def IsSteenrodInvariant (p h : ℕ) (I : Ideal (MvPolynomial (Fin h) (ZMod p))) : Prop :=
  ∀ f ∈ I, ∀ k : ℕ, steenrodPower p h k f ∈ I

/-- An ideal of `R[t_1, …, t_h]` is homogeneous if it contains every homogeneous component
of each of its elements. -/
def IsHomogeneousIdeal {R : Type*} [CommSemiring R] {h : ℕ}
    (I : Ideal (MvPolynomial (Fin h) R)) : Prop :=
  ∀ f ∈ I, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I

/-- The scalar extension `L ⊗_{𝔽_p} 𝔽̄_p ⊆ 𝔽̄_p^h` of an `𝔽_p`-linear subspace `L ⊆ 𝔽_p^h`,
realized as the `𝔽̄_p`-linear span of the image of `L` in `Fin h → 𝔽̄_p`. -/
def linearSubspaceExtension (p h : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) (Fin h → ZMod p)) :
    Submodule (AlgebraicClosure (ZMod p)) (Fin h → AlgebraicClosure (ZMod p)) :=
  Submodule.span (AlgebraicClosure (ZMod p))
    ((fun (v : Fin h → ZMod p) (i : Fin h) =>
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (v i)) '' (L : Set (Fin h → ZMod p)))

/-- The maximum `𝔽_p`-dimension of a linear subspace `L ⊆ 𝔽_p^h` on whose scalar extension
`L ⊗_{𝔽_p} 𝔽̄_p` every polynomial `f ∈ I` vanishes identically. -/
def serreMaxLinearDim (p h : ℕ) [Fact p.Prime]
    (I : Ideal (MvPolynomial (Fin h) (ZMod p))) : ℕ :=
  sSup { d : ℕ | ∃ L : Submodule (ZMod p) (Fin h → ZMod p),
    Module.finrank (ZMod p) L = d ∧
    ∀ f ∈ I, ∀ v ∈ linearSubspaceExtension p h L, MvPolynomial.aeval v f = 0 }

/-- The irrelevant maximal ideal `(X_0, …, X_{h-1})` of `R[X_0, …, X_{h-1}]`. -/
def irrelevantIdeal (R : Type*) [CommSemiring R] (h : ℕ) :
    Ideal (MvPolynomial (Fin h) R) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin h → MvPolynomial (Fin h) R))

/-- An ideal of a quotient `R[X_0,…,X_{h-1}] ⧸ J` (with `J` homogeneous) is homogeneous if its
preimage in `R[X_0,…,X_{h-1}]` is homogeneous. -/
def IsHomogeneousQuotientIdeal {R : Type*} [CommRing R] {h : ℕ}
    (J : Ideal (MvPolynomial (Fin h) R))
    (I : Ideal (MvPolynomial (Fin h) R ⧸ J)) : Prop :=
  IsHomogeneousIdeal (I.comap (Ideal.Quotient.mk J))

/-- The `i`-th generic coordinate `t_i ∈ K = Frac(k[T_1,…,T_N] ⧸ p_Z)` of the irreducible
subvariety `Z = V(p_Z) ⊆ 𝔸^N_k`. -/
def genericCoord {k : Type*} [Field k] {N : ℕ}
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime] (i : Fin N) :
    FractionRing (MvPolynomial (Fin N) k ⧸ p_Z) :=
  algebraMap (MvPolynomial (Fin N) k ⧸ p_Z) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
    (Ideal.Quotient.mk p_Z (MvPolynomial.X i))

/-- Restriction of a form `f ∈ k[u_1,…,u_h]` to a `K`-linear subspace `V ⊆ K^h` equipped with
linear coordinates from a basis `b : Module.Basis (Fin e) K V`. -/
def restrictFormToSubspace {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {h e : ℕ} (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    (f : MvPolynomial (Fin h) k) : MvPolynomial (Fin e) K :=
  MvPolynomial.aeval
    (fun j : Fin h => ∑ l : Fin e, MvPolynomial.C ((b l : Fin h → K) j) * MvPolynomial.X l)
    (MvPolynomial.map (algebraMap k K) f)

/-- The restricted universal `p`-th power form `P_y|_V(ξ) = ∑_i t_i F̃_i(ξ)^p ∈ K[ξ_1,…,ξ_e]`. -/
def universalPolyP {k : Type*} [Field k] (p N h e : ℕ)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) :
    MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) :=
  ∑ i : Fin N, MvPolynomial.C (genericCoord p_Z i) * (restrictFormToSubspace V b (F i)) ^ p

/-- The restricted universal Frobenius-root form `Q_y|_V(ξ) ∈ L_0[ξ_1,…,ξ_e]`, realized in
`K[ξ_1,…,ξ_e]` under the `K`-algebra isomorphism `L_0 = K^{1/p} ≃+* K` (`z ↦ z^p`, under which
`K ↪ L_0` is `frobenius K p`, `t_i^{1/p} ↦ t_i`, and `F̃_i ↦ map (frobenius K p) F̃_i`). -/
def universalPolyQ {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) :
    MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) :=
  let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  ∑ i : Fin N, MvPolynomial.C (genericCoord p_Z i) *
    MvPolynomial.map (frobenius K p) (restrictFormToSubspace V b (F i))

/-- The graded hypersurface coordinate ring `A_0 = R_0 ⧸ (Q_y|_V)` of Theorem 9.1(b). -/
abbrev universalHypersurfaceRing {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) : Type _ :=
  MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) ⧸
    Ideal.span {universalPolyQ p N h e p_Z V b F}

/-- The irrelevant maximal ideal `𝔪_0 = (ξ_1,…,ξ_e) ⧸ (Q_y|_V)` of `A_0`. -/
def universalIrrelevantIdeal {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) :
    Ideal (universalHypersurfaceRing p N h e p_Z V b F) :=
  (irrelevantIdeal (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) e).map
    (Ideal.Quotient.mk (Ideal.span {universalPolyQ p N h e p_Z V b F}))

/-- The Jacobian ideal `(Q, ∂Q/∂u_0, …, ∂Q/∂u_{h-1})` defining the singular locus of `{Q = 0}`. -/
def jacobianIdeal {L : Type*} [CommRing L] {h : ℕ} (Q : MvPolynomial (Fin h) L) :
    Ideal (MvPolynomial (Fin h) L) :=
  Ideal.span ({Q} ∪ Set.range (fun i : Fin h => MvPolynomial.pderiv i Q))

/-- The generic linear combination `Q_y(u) = ∑_i t_i F_i(u) ∈ K[u_1,…,u_h]` over `K = k(Z)`. -/
def genericLinearForm {k : Type*} [Field k] {N h : ℕ}
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (F : Fin N → MvPolynomial (Fin h) k) :
    MvPolynomial (Fin h) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) :=
  ∑ i : Fin N, MvPolynomial.C (genericCoord p_Z i) *
    MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))) (F i)

/-- The sharp counterexample family of Remark 15.3 (`pdiv:sharp`):
`F_i(x_1, y_0,…,y_{r-1}, z_0,…,z_{r-1}) = y_i^p + x_1^{p-1} z_i` in `2r + 1` variables. -/
def pdivSharpForms (k : Type*) [CommRing k] (p r : ℕ) (i : Fin r) :
    MvPolynomial (Fin (2 * r + 1)) k :=
  MvPolynomial.X ⟨i.val + 1,
      Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt)
        (Nat.succ_le_succ (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩ ^ p +
    MvPolynomial.X (0 : Fin (2 * r + 1)) ^ (p - 1) *
      MvPolynomial.X ⟨r + 1 + i.val,
        lt_of_eq_of_lt (Nat.add_right_comm r 1 i.val)
          (lt_of_lt_of_eq (Nat.add_lt_add_right (Nat.add_lt_add_left i.isLt r) 1)
            (congrArg (· + 1) (Nat.two_mul r).symm))⟩

/-! ## Compared Theorems -/

/-- **Theorem 9.1(a) (Schmidt rank lower bound):**
Over any perfect field `k` of prime characteristic `p`, for homogeneous degree-`d₀` forms
`F_0,…,F_{N-1} ∈ k[u_0,…,u_{h-1}]` (`d₀ ≥ 1`) generating an ideal of height `≥ r`, a prime
`p_Z ⊂ k[T_0,…,T_{N-1}]` of height `c`, and a `K`-subspace `V ⊆ K^h` of codimension `s = h - e`,
if `r - c - s > 2 * k₀`, then `Q_y|_V` cannot be written as `∑ α : Fin k₀, C α * A α` with
homogeneous `A α, C α ∈ R_0` of positive degrees. -/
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
        universalPolyQ p N h e p_Z V b F = ∑ α : Fin k₀, C α * A α := by sorry

/-- **Theorem 9.1(a) (Irreducibility of `Q_y|_V`):**
Under the hypotheses of Theorem 9.1(a), whenever `r - c - s ≥ 3`, `Q_y|_V` is irreducible in `R_0`. -/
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
    Irreducible (universalPolyQ p N h e p_Z V b F) := by sorry

/-- **Theorem 9.1(a) (Irreducibility and degree of `P_y|_V`):**
Under the hypotheses of Theorem 9.1(a), whenever `r - c - s ≥ 3`, `P_y|_V` is irreducible in
`K[ξ_1,…,ξ_e]` of total degree `p * d₀`. -/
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
      (universalPolyP p N h e p_Z V b F).totalDegree = p * d₀ := by sorry

/-- **Theorem 9.1(b) (High-codimension regularity of `A_0 = R_0 ⧸ (Q_y|_V)`):**
Whenever `r - c - s ≥ 5`, `A_0` is an integral domain and `A_{0, q}` is a regular local ring
for every prime `q` of `A_0` with `q.height ≤ r - c - s - 2` (in particular regular in
codimension `≤ 3`). -/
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
        IsRegularLocalRing (Localization.AtPrime q) := by sorry

/-- **Theorem 9.1(b) (Universal graded UFD and codimension-2 complete intersection):**
Assuming `r - c - s ≥ 5` and Grothendieck's parafactoriality conclusion
(SGA 2, Exp. XI, Cor. 3.14: `UniqueFactorizationMonoid A_loc` for the localization `A_loc`
of `A_0` at the irrelevant maximal ideal `m₀`), `A_0` itself is a unique factorization domain
and every homogeneous height-2 prime `Q₂ ⊂ R_0` containing `Q_y|_V` is a complete intersection
`Q₂ = (Q_y|_V, G)` for a homogeneous polynomial `G ∈ R_0` of positive degree. -/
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
              0 < dG ∧ G.IsHomogeneous dG ∧ Q₂ = Ideal.span {Q, G} := by sorry

/-- **Lemma 12.1 (`zero:inter`, explicit Zariski-open form in coordinates):**
Over an algebraically closed field `k`, given `r ≥ 1`, `t < r`, a bilinear map
`m : (Fin r → k) →ₗ[k] ((Fin a → k) →ₗ[k] (Fin b → k))` with `m z` injective for all `z ≠ 0`,
and a `t`-dimensional subspace `L ⊆ k^b`, there exists a nonzero polynomial `P ∈ k[z_0,…,z_{r-1}]`
such that `m z (k^a) ∩ L = {0}` for every `z` in the nonempty Zariski-open set `{P ≠ 0}`. -/
theorem zero_inter_coords {k : Type u} [Field k] [IsAlgClosed k]
    {r a b t : ℕ} (_hr : 1 ≤ r) (htr : t < r)
    (m : (Fin r → k) →ₗ[k] ((Fin a → k) →ₗ[k] (Fin b → k)))
    (hm_inj : ∀ z : Fin r → k, z ≠ 0 → Function.Injective (m z))
    (L : Submodule k (Fin b → k)) (hL : Module.finrank k L = t) :
    ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
      ∀ z : Fin r → k, MvPolynomial.aeval z P ≠ 0 →
        ∀ v : Fin a → k, m z v ∈ L → v = 0 := by sorry

/-- **Lemma 12.1 (`zero:inter`, coordinate-free existence form):**
Over an algebraically closed field `k`, for finite-dimensional spaces `W, V₀, V₁` with
`dim W = r ≥ 2`, `m : W →ₗ[k] (V₀ →ₗ[k] V₁)` injective for every `z ≠ 0`, and a subspace
`L ⊆ V₁` of dimension `t < r`, there exists `z ∈ W \ {0}` with `m z (V₀) ∩ L = {0}`. -/
theorem zero_inter {k : Type u} [Field k] [IsAlgClosed k]
    {W V₀ V₁ : Type u}
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    [AddCommGroup V₀] [Module k V₀] [Module.Finite k V₀]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    {r t : ℕ} (hr : 2 ≤ r) (hW : Module.finrank k W = r)
    (m : W →ₗ[k] (V₀ →ₗ[k] V₁))
    (hm_inj : ∀ z : W, z ≠ 0 → Function.Injective (m z))
    (L : Submodule k V₁) (hL : Module.finrank k L = t) (htr : t < r) :
    ∃ z : W, z ≠ 0 ∧ ∀ v : V₀, m z v ∈ L → v = 0 := by sorry

/-- **Theorem 14.1(b) (Elementary Serre height formula):**
For any odd prime `p`, any `h`, and any proper homogeneous `𝒜_p`-invariant ideal
`I ⊂ 𝔽_p[t_1, …, t_h]` (with `𝒫^1(t_i) = t_i^p` and `𝒫^k(t_i) = 0` for `k ≥ 2`),
`ht(I) = h - max { dim_{𝔽_p}(L) : L ⊆ 𝔽_p^h linear, f|_{L ⊗ 𝔽̄_p} ≡ 0 ∀ f ∈ I }`. -/
theorem serre_height_formula (p h : ℕ) [Fact p.Prime] (_hp_odd : p ≠ 2)
    (I : Ideal (MvPolynomial (Fin h) (ZMod p)))
    (hI_proper : I ≠ ⊤)
    (hI_hom : IsHomogeneousIdeal I)
    (hI_inv : IsSteenrodInvariant p h I) :
    I.height = ((h - serreMaxLinearDim p h I : ℕ) : ℕ∞) := by sorry

/-- **Lemma 15.1 (`proj:span`, projective lower-degree span lemma):**
For any field `k₀`, a homogeneous prime `p_W < irrelevantIdeal k₀ h` (defining a nonempty
irreducible projective subvariety `W ⊆ ℙ^{h-1}_{k₀}` of dimension `h - 1 - ht(p_W)`), and
homogeneous forms `F_0,…,F_{N-1}` of common degree `D ≥ 1` whose restriction to `Ŵ` lies in the
`k₀(Ŵ)`-span of `m` rows `A_α` of polynomials of degrees `< D`: if `ht(p_W) + m < h`
(i.e. `dim W ≥ m`), then `p_W ⊔ span(F) < irrelevantIdeal k₀ h` (nonempty projective
intersection) and `ht(p_W ⊔ span(F)) ≤ ht(p_W) + m` (i.e. `dim(W ∩ V(F)) ≥ dim W - m`). -/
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
    (p_W ⊔ Ideal.span (Set.range F)).height ≤ p_W.height + (m : ℕ∞) := by sorry

/-- **Theorem 15.2 (`sing:codim`, main form over `K = k(Z)`):**
Assume `(d₀ : k) ≠ 0` (`d₀ ≥ 1`, i.e., `p ∤ d₀` in characteristic `p`), `F_0,…,F_{N-1}` are
homogeneous of degree `d₀` with `ht(F_0,…,F_{N-1}) ≥ r`, and `p_Z` is a prime of height `≤ c`
with `c < r`. Then `Q_y ≠ 0` and `(jacobianIdeal Q_y).height ≥ r - c`. -/
theorem sing_codim {k : Type u} [Field k] {N h d₀ r c : ℕ}
    (hd₀ : 1 ≤ d₀) (hd₀_ne : (d₀ : k) ≠ 0)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (hpZ_ht : p_Z.height ≤ (c : ℕ∞))
    (hrc : c < r) :
    genericLinearForm p_Z F ≠ 0 ∧
    ((r - c : ℕ) : ℕ∞) ≤ (jacobianIdeal (genericLinearForm p_Z F)).height := by sorry

/-- **Theorem 15.2 (`sing:codim`, base change to any field extension `L/K`, including `L̄_0`):**
Under the hypotheses of `sing_codim`, the same non-vanishing and Jacobian height lower bound
`≥ r - c` hold after base change along any field homomorphism `φ : K →+* L`. -/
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
    ((r - c : ℕ) : ℕ∞) ≤ (jacobianIdeal (MvPolynomial.map φ (genericLinearForm p_Z F))).height := by sorry

/-- **Theorem 15.2 (`sing:codim`, `k`-linear subspace `V₀ ⊆ k^h` of codimension `s`):**
Restricting `F_0,…,F_{N-1}` to a `k`-linear subspace `V₀ ⊆ k^h` of codimension `s = h - e`
with `r - c - s ≥ 1` yields `Q_y|_{V₀} ≠ 0` and `(jacobianIdeal (Q_y|_{V₀})).height ≥ r - c - s`. -/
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
    ((r - c - s : ℕ) : ℕ∞) ≤ (jacobianIdeal (genericLinearForm p_Z F_V₀)).height := by sorry

/-- **Theorem 15.2 (`sing:codim`, characteristic-`p` `universalPolyQ` form over `K` and `K̄`):**
Over any perfect field `k` of prime characteristic `p` with `p ∤ d₀`, for a `k`-linear subspace
`V₀ ⊆ k^h` of codimension `s = h - e` (`r - c - s ≥ 1`), `universalPolyQ` is nonzero and its
Jacobian ideal has height `≥ r - c - s` both over `K` and over `AlgebraicClosure K`. -/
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
          (universalPolyQ p N h e p_Z V b F))).height := by sorry

/-- **Remark 15.3 (`pdiv:sharp`, sharpness of `p ∤ d₀`):**
For any odd prime `p ≥ 3`, any field `k` of characteristic `p`, and any `r ≥ 2`, the `r`
homogeneous degree-`p` forms `F_i = y_i^p + x_1^{p-1} z_i` in `2r + 1` variables generate an
ideal of height `r`, yet for `Z = 𝔸^r_k` (`p_Z = ⊥`) the Jacobian ideal of `Q_y` has height
at most `2` over both `K` and `AlgebraicClosure K`. -/
theorem pdiv_sharp (k : Type*) [Field k] (p r : ℕ) [Fact p.Prime] [CharP k p]
    (hp3 : 3 ≤ p) (_hr : 2 ≤ r) :
    let F := pdivSharpForms k p r
    let K := FractionRing (MvPolynomial (Fin r) k ⧸ (⊥ : Ideal (MvPolynomial (Fin r) k)))
    let Q_y := genericLinearForm (⊥ : Ideal (MvPolynomial (Fin r) k)) F
    (∀ i, (F i).IsHomogeneous p) ∧
    (Ideal.span (Set.range F)).height = (r : ℕ∞) ∧
    (jacobianIdeal Q_y).height ≤ 2 ∧
    (jacobianIdeal (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) Q_y)).height ≤ 2 := by sorry

end CarlssonChow
