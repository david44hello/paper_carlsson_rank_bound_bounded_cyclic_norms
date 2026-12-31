-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section
noncomputable section

namespace CarlssonChow

/-! # Core Definitions for Higher-Codimension Chow Obstructions

All definitions used by the compared main statements live in this single file.
-/

/-! ## Section 14: Steenrod action and Serre's height formula -/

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

/-! ## Section 9 & Section 15: Universal hypersurfaces, Schmidt rank, factoriality, and singular locus -/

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
`K ↪ L_0` is `frobenius K p`, `t_i^{1/p} ↦ t_i`, and `F̃_i ↦ map (frobenius K p) F̃_i`).
In characteristic `p`, `MvPolynomial.map (frobenius K p) (universalPolyP ...) = (universalPolyQ ...)^p`. -/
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

end CarlssonChow
