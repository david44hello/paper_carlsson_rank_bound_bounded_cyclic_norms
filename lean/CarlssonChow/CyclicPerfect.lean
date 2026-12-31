-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

universe u

namespace CarlssonChow

/-! # Sections 4(c) and 5: Minimal Bounded Free Models over `K[t]/(t^p)` and Frobenius Splitting

This module formalizes:
1. **Theorem 4.1(c) (`der:family`(c))**: For a field `K`, integer `p ≥ 1`, a cochain complex `D`
   of finite-dimensional `K`-vector spaces with a commuting nilpotent operator `x` (`x^p = 0`),
   and a minimal bounded free `K[t]/(t^p)`-model `P` of ranks `β : ℤ → ℕ` equipped with
   equivariant chain maps `i : P → D`, `r : D → P` where `i` is a quasi-isomorphism and
   `r ∘ i` is equivariantly chain-homotopic to `id_P`:
   - `dim_K ker(x|_{H^j(D)}) ≤ β j ≤ dim_K H^j(x^{p-1} D)` for every `j : ℤ`;
   - `(x j)^{p-1} = 0 → H^j(D) = 0`;
   - if `d` is a lower bound on nonzero cohomology (`∀ j < d, H^j(D) = 0`), then `β j = 0`
     for all `j < d` (`P^{< d} = 0`), and `β d = dim_K ker(x|_{H^d(D)})`.
2. **Lemma 5.1 (`rel:split`) minimal-retraction & Frobenius duality core**:
   - Over any local ring `Λ`, any matrix `M ≡ I (mod 𝔪_Λ)` has `IsUnit M.det` (so `g ∘ f`
     is degreewise invertible on a minimal free model `P`, yielding a genuine retraction
     `r = (g ∘ f)⁻¹ ∘ g` with `r ∘ f = id_P`).
   - Frobenius algebra self-duality `Λ ≅ Hom_S(Λ, S)` as `Λ`-modules for `Λ = S[t]/(t^p)`
     over ANY commutative ring `S` via the `(p - 1)`-th coefficient pairing.
-/

/-! ## Section 1: Elementary nilpotent linear algebra on finite-dimensional spaces -/

section NilpotentLinear

/-- Rank-nullity consequence: for an endomorphism `T` of a finite-dimensional `K`-vector space
`V` and any `T`-invariant submodule `W ≤ V`, the induced operator on `V ⧸ W` has kernel
dimension at most `dim ker T`. -/
lemma finrank_ker_quotient_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (T : V →ₗ[K] V) (W : Submodule K V) (hW : ∀ w ∈ W, T w ∈ W) :
    let Tq : (V ⧸ W) →ₗ[K] (V ⧸ W) :=
      W.liftQ (W.mkQ.comp T) (fun w hw => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hW w hw)
    Module.finrank K (LinearMap.ker Tq) ≤ Module.finrank K (LinearMap.ker T) := by
  intro Tq
  have hrn_V := LinearMap.finrank_range_add_finrank_ker T
  have hrn_Q := LinearMap.finrank_range_add_finrank_ker Tq
  let qMap : V →ₗ[K] ((V ⧸ W) ⧸ LinearMap.range Tq) :=
    (LinearMap.range Tq).mkQ.comp W.mkQ
  have hker_le : LinearMap.range T ≤ LinearMap.ker qMap := by
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.mem_ker, qMap, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨W.mkQ v, ?_⟩
    simp [Tq]
  let surj : (V ⧸ LinearMap.range T) →ₗ[K] ((V ⧸ W) ⧸ LinearMap.range Tq) :=
    (LinearMap.range T).liftQ qMap hker_le
  have hsurj : Function.Surjective surj := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hle_quot : Module.finrank K ((V ⧸ W) ⧸ LinearMap.range Tq) ≤
      Module.finrank K (V ⧸ LinearMap.range T) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hquot_V := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
  have hquot_Q := Submodule.finrank_quotient_add_finrank (LinearMap.range Tq)
  omega

/-- Submodule version: for any `T`-invariant submodule `N ≤ V`, `dim ker(T|_N) ≤ dim ker T`. -/
lemma finrank_ker_restrict_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (T : V →ₗ[K] V) (N : Submodule K V) (hN : ∀ v ∈ N, T v ∈ N) :
    Module.finrank K (LinearMap.ker (T.restrict hN)) ≤ Module.finrank K (LinearMap.ker T) := by
  let emb : LinearMap.ker (T.restrict hN) →ₗ[K] LinearMap.ker T :=
    { toFun := fun x => ⟨x.1.1, by
        have hx := x.2
        rw [LinearMap.mem_ker] at hx ⊢
        exact congrArg Subtype.val hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hemb_inj : Function.Injective emb := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker T → V) hxy))
  exact LinearMap.finrank_le_finrank_of_injective hemb_inj

/-- If a linear endomorphism `T` of `V` is nilpotent (`T ^ p = 0`) and `ker T = ⊥`, then
`Subsingleton V` (i.e. `V = 0`). -/
lemma subsingleton_of_nilpotent_ker_eq_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} (T : V →ₗ[K] V) (hT : T ^ p = 0) (hker : LinearMap.ker T = ⊥) :
    Subsingleton V := by
  have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hker
  have hinj_pow : ∀ m : ℕ, Function.Injective (T ^ m) := by
    intro m
    induction m with
    | zero => exact Function.injective_id
    | succ m ih =>
      rw [pow_succ']
      exact hinj.comp ih
  refine ⟨fun a b => hinj_pow p ?_⟩
  simp [hT]

end NilpotentLinear

/-! ## Section 2: Cyclic operator model `A = K[t]/(t^p)` and Theorem 4.1(c) (`der:family`(c)) -/

section Theorem41c

/-- Truncated polynomial algebra `K[t]/(t^p)` modeled as `Fin p → K` with standard shift
operator `t (a_0, a_1, …, a_{p-1}) = (0, a_0, …, a_{p-2})`. -/
def cyclicShift (K : Type*) [Field K] (p : ℕ) : (Fin p → K) →ₗ[K] (Fin p → K) where
  toFun v i := if hi : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0
  map_add' u v := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp

lemma cyclicShift_pow_apply {K : Type*} [Field K] {p : ℕ} (k : ℕ) (v : Fin p → K) (i : Fin p) :
    ((cyclicShift K p) ^ k) v i =
      if hi : k ≤ i.val then v ⟨i.val - k, by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (if hi : 0 < i.val then ((cyclicShift K p) ^ k) v ⟨i.val - 1, by omega⟩ else 0) = _
    split_ifs with h1 h2 h3
    · rw [ih]
      have hk : k ≤ i.val - 1 := by omega
      simp only [hk, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · rw [ih]
      have hk : ¬ (k ≤ i.val - 1) := by omega
      simp [hk]
    · omega
    · rfl

lemma cyclicShift_pow_self {K : Type*} [Field K] (p : ℕ) :
    (cyclicShift K p) ^ p = 0 := by
  apply LinearMap.ext; intro v; ext i
  rw [cyclicShift_pow_apply]
  have hnot : ¬ (p ≤ i.val) := by omega
  simp [hnot]

/-- Kernel of `t` on `K[t]/(t^p)` is the 1-dimensional socle `t^{p-1} (K[t]/(t^p))` (for `p ≥ 1`). -/
lemma ker_cyclicShift_eq_range_pow {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p) :
    LinearMap.ker (cyclicShift K p) = LinearMap.range ((cyclicShift K p) ^ (p - 1)) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hv
    refine ⟨fun _ => v ⟨p - 1, by omega⟩, ?_⟩
    ext i
    rw [cyclicShift_pow_apply]
    split_ifs with hi
    · have hi_eq : i = ⟨p - 1, by omega⟩ := by ext; dsimp; omega
      rw [hi_eq]
    · have hi1 : i.val + 1 < p := by omega
      have h0 := congrFun hv ⟨i.val + 1, hi1⟩
      have hpos : 0 < (⟨i.val + 1, hi1⟩ : Fin p).val := by dsimp; omega
      simp only [cyclicShift, LinearMap.coe_mk, AddHom.coe_mk, hpos, ↓reduceDIte,
        Pi.zero_apply] at h0
      have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin p) = i := by ext; simp
      rw [heq] at h0
      exact h0.symm
  · rintro ⟨w, rfl⟩
    ext i
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hp, cyclicShift_pow_self]
    rfl

/-- On a free module `Fin β → (Fin p → K)`, the coordinatewise shift `t` satisfies `t^p = 0`,
`ker t = im t^{p-1}`, and `dim_K (im t^{p-1}) = β` (for `p ≥ 1`). -/
def freeCyclicShift (K : Type*) [Field K] (p β : ℕ) :
    (Fin β → Fin p → K) →ₗ[K] (Fin β → Fin p → K) where
  toFun v α := cyclicShift K p (v α)
  map_add' u v := by funext α; exact map_add (cyclicShift K p) (u α) (v α)
  map_smul' c v := by funext α; exact map_smul (cyclicShift K p) c (v α)

lemma freeCyclicShift_pow_apply {K : Type*} [Field K] {p β : ℕ} (k : ℕ)
    (v : Fin β → Fin p → K) (α : Fin β) :
    ((freeCyclicShift K p β) ^ k) v α = ((cyclicShift K p) ^ k) (v α) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg (cyclicShift K p) ih

lemma freeCyclicShift_pow_self {K : Type*} [Field K] (p β : ℕ) :
    (freeCyclicShift K p β) ^ p = 0 := by
  apply LinearMap.ext; intro v; ext α i
  rw [freeCyclicShift_pow_apply, cyclicShift_pow_self]
  rfl

lemma ker_freeCyclicShift_eq_range_pow {K : Type*} [Field K] {p β : ℕ} (hp : 1 ≤ p) :
    LinearMap.ker (freeCyclicShift K p β) = LinearMap.range ((freeCyclicShift K p β) ^ (p - 1)) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hv
    have hall : ∀ α : Fin β, ∃ w : Fin p → K, ((cyclicShift K p) ^ (p - 1)) w = v α := by
      intro α
      have hα : v α ∈ LinearMap.ker (cyclicShift K p) := by
        rw [LinearMap.mem_ker]
        exact congrFun hv α
      rw [ker_cyclicShift_eq_range_pow hp, LinearMap.mem_range] at hα
      exact hα
    choose w hw using hall
    refine ⟨w, ?_⟩
    ext α i
    rw [freeCyclicShift_pow_apply, hw α]
  · rintro ⟨w, rfl⟩
    ext α i
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hp, freeCyclicShift_pow_self]
    rfl

lemma finrank_range_freeCyclicShift_pow {K : Type*} [Field K] {p β : ℕ} (hp : 1 ≤ p) :
    Module.finrank K (LinearMap.range ((freeCyclicShift K p β) ^ (p - 1))) = β := by
  let ev : LinearMap.range ((freeCyclicShift K p β) ^ (p - 1)) ≃ₗ[K] (Fin β → K) :=
    { toFun := fun v α => v.1 α ⟨p - 1, by omega⟩
      invFun := fun c => ⟨fun α i => if i.val = p - 1 then c α else 0, by
        refine ⟨fun α _ => c α, ?_⟩
        ext α i
        rw [freeCyclicShift_pow_apply, cyclicShift_pow_apply]
        by_cases h1 : i.val = p - 1
        · simp [h1]
        · have h2 : ¬ (p - 1 ≤ i.val) := by omega
          simp [h1, h2]⟩
      left_inv := fun v => by
        rcases v with ⟨u, ⟨w, rfl⟩⟩
        apply Subtype.ext
        ext α i
        simp only [freeCyclicShift_pow_apply, cyclicShift_pow_apply]
        by_cases h1 : i.val = p - 1
        · simp [h1]
        · have h2 : ¬ (p - 1 ≤ i.val) := by omega
          simp [h1, h2]
      right_inv := fun c => by ext α; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [ev.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- A `ℤ`-indexed cochain complex of finite-dimensional `K`-vector spaces with a commuting
nilpotent operator `x` satisfying `x^p = 0` (representing a bounded complex of finite
`K[t]/(t^p)`-modules). -/
structure CyclicComplex (K : Type u) [Field K] (p : ℕ) where
  V : ℤ → Type u
  [instAdd : ∀ j, AddCommGroup (V j)]
  [instMod : ∀ j, Module K (V j)]
  [instFin : ∀ j, Module.Finite K (V j)]
  d : ∀ j, V j →ₗ[K] V (j + 1)
  d_comp_d : ∀ j, (d (j + 1)).comp (d j) = 0
  x : ∀ j, V j →ₗ[K] V j
  x_pow : ∀ j, (x j) ^ p = 0
  d_comm_x : ∀ j, (d j).comp (x j) = (x (j + 1)).comp (d j)

attribute [instance] CyclicComplex.instAdd CyclicComplex.instMod CyclicComplex.instFin

namespace CyclicComplex

variable {K : Type*} [Field K] {p : ℕ}

/-- Transport `D.V i ≃ₗ[K] D.V j` along an index equality `i = j`. -/
def castV (D : CyclicComplex K p) {i j : ℤ} (h : i = j) : D.V i ≃ₗ[K] D.V j :=
  h ▸ LinearEquiv.refl K (D.V i)

lemma castV_comm_x (D : CyclicComplex K p) {i j : ℤ} (h : i = j) :
    (D.castV h).toLinearMap.comp (D.x i) = (D.x j).comp (D.castV h).toLinearMap := by
  subst h; rfl

/-- Incoming differential `D.V (j - 1) →ₗ[K] D.V j` transported along `j - 1 + 1 = j`. -/
def dPrev (D : CyclicComplex K p) (j : ℤ) : D.V (j - 1) →ₗ[K] D.V j :=
  (D.castV (show j - 1 + 1 = j by omega)).toLinearMap.comp (D.d (j - 1))

lemma dPrev_comm_x (D : CyclicComplex K p) (j : ℤ) :
    (D.dPrev j).comp (D.x (j - 1)) = (D.x j).comp (D.dPrev j) := by
  unfold dPrev
  rw [LinearMap.comp_assoc, D.d_comm_x (j - 1), ← LinearMap.comp_assoc,
    D.castV_comm_x (show j - 1 + 1 = j by omega), LinearMap.comp_assoc]

/-- The `j`-th coboundary submodule `im(d^{j-1}) ⊆ ker(d^j)`. -/
def imSub (D : CyclicComplex K p) (j : ℤ) : Submodule K (LinearMap.ker (D.d j)) :=
  Submodule.comap (LinearMap.ker (D.d j)).subtype (LinearMap.range (D.dPrev j))

abbrev Cohom (D : CyclicComplex K p) (j : ℤ) : Type _ :=
  LinearMap.ker (D.d j) ⧸ D.imSub j

lemma x_maps_ker (D : CyclicComplex K p) (j : ℤ) :
    ∀ v ∈ LinearMap.ker (D.d j), D.x j v ∈ LinearMap.ker (D.d j) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have hc := LinearMap.congr_fun (D.d_comm_x j) v
  simp only [LinearMap.comp_apply] at hc
  rw [hc, hv, map_zero]

lemma x_maps_imSub (D : CyclicComplex K p) (j : ℤ) :
    ∀ v ∈ D.imSub j, (D.x j).restrict (D.x_maps_ker j) v ∈ D.imSub j := by
  rintro ⟨v, hv_ker⟩ ⟨u, hu⟩
  refine ⟨D.x (j - 1) u, ?_⟩
  have hc := LinearMap.congr_fun (D.dPrev_comm_x j) u
  simp only [LinearMap.comp_apply] at hc
  change D.dPrev j (D.x (j - 1) u) = D.x j v
  have hv : D.dPrev j u = v := hu
  rw [hc, hv]

/-- The induced action of `x` on cohomology `H^j(D)`. -/
def cohomX (D : CyclicComplex K p) (j : ℤ) : D.Cohom j →ₗ[K] D.Cohom j :=
  (D.imSub j).liftQ ((D.imSub j).mkQ.comp ((D.x j).restrict (D.x_maps_ker j)))
    (fun w hw => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact D.x_maps_imSub j w hw)

lemma cohomX_pow_self (D : CyclicComplex K p) (j : ℤ) :
    (D.cohomX j) ^ p = 0 := by
  apply LinearMap.ext; intro z
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective (D.imSub j) z
  have hpow : ∀ n : ℕ, ((D.cohomX j) ^ n) (Submodule.Quotient.mk ⟨v, hv⟩) =
      Submodule.Quotient.mk ⟨((D.x j) ^ n) v, by
        induction n with
        | zero => exact hv
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp]
          exact D.x_maps_ker j _ ih⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change (Submodule.Quotient.mk (⟨D.x j (((D.x j) ^ m) v), _⟩ : LinearMap.ker (D.d j)) : D.Cohom j) =
        Submodule.Quotient.mk (⟨((D.x j) ^ (m + 1)) v, _⟩ : LinearMap.ker (D.d j))
      congr 1; apply Subtype.ext
      change D.x j (((D.x j) ^ m) v) = ((D.x j) ^ (m + 1)) v
      rw [pow_succ', mul_apply_eq_comp]
  rw [hpow p]
  simp only [D.x_pow j, LinearMap.zero_apply]
  rfl

/-- The norm-image subcomplex `x^{p-1} D`, with term `LinearMap.range ((D.x j) ^ (p - 1))`. -/
def normSubcomplex (D : CyclicComplex K p) : CyclicComplex K p where
  V j := LinearMap.range ((D.x j) ^ (p - 1))
  d j := (D.d j).restrict fun v hv => by
    obtain ⟨u, rfl⟩ := hv
    refine ⟨D.d j u, ?_⟩
    have hcomm : ∀ n : ℕ, (D.d j).comp ((D.x j) ^ n) = ((D.x (j + 1)) ^ n).comp (D.d j) := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        apply LinearMap.ext; intro w
        simp only [LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]
        have h1 := LinearMap.congr_fun (D.d_comm_x j) (((D.x j) ^ m) w)
        have h2 := LinearMap.congr_fun ih w
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2]
    exact (LinearMap.congr_fun (hcomm (p - 1)) u).symm
  d_comp_d j := by
    apply LinearMap.ext; intro ⟨v, _⟩
    apply Subtype.ext
    exact LinearMap.congr_fun (D.d_comp_d j) v
  x j := (D.x j).restrict fun v hv => by
    obtain ⟨u, rfl⟩ := hv
    refine ⟨D.x j u, ?_⟩
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  x_pow j := by
    apply LinearMap.ext; intro ⟨v, hv⟩
    apply Subtype.ext
    let T : LinearMap.range ((D.x j) ^ (p - 1)) →ₗ[K] LinearMap.range ((D.x j) ^ (p - 1)) :=
      (D.x j).restrict fun v hv => by
        obtain ⟨u, rfl⟩ := hv
        exact ⟨D.x j u, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
    have hpow : ∀ n : ℕ, ∀ w : LinearMap.range ((D.x j) ^ (p - 1)),
        ((T ^ n) w).1 = ((D.x j) ^ n) w.1 := by
      intro n w
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg (D.x j) ih
    change ((T ^ p) ⟨v, hv⟩).1 = 0
    rw [hpow p, D.x_pow j]
    rfl
  d_comm_x j := by
    apply LinearMap.ext; intro ⟨v, _⟩
    apply Subtype.ext
    exact LinearMap.congr_fun (D.d_comm_x j) v

/-- Equivariant chain map between `CyclicComplex`es. -/
structure ChainMap (C D : CyclicComplex K p) where
  f : ∀ j, C.V j →ₗ[K] D.V j
  comm_d : ∀ j, (D.d j).comp (f j) = (f (j + 1)).comp (C.d j)
  comm_x : ∀ j, (D.x j).comp (f j) = (f j).comp (C.x j)

lemma ChainMap.comm_castV {C D : CyclicComplex K p} (φ : ChainMap C D) {i j : ℤ} (h : i = j) :
    (D.castV h).toLinearMap.comp (φ.f i) = (φ.f j).comp (C.castV h).toLinearMap := by
  subst h; rfl

lemma ChainMap.comm_dPrev {C D : CyclicComplex K p} (φ : ChainMap C D) (j : ℤ) :
    (D.dPrev j).comp (φ.f (j - 1)) = (φ.f j).comp (C.dPrev j) := by
  unfold dPrev
  rw [LinearMap.comp_assoc, φ.comm_d (j - 1), ← LinearMap.comp_assoc,
    φ.comm_castV (show j - 1 + 1 = j by omega), LinearMap.comp_assoc]

/-- Induced map on cohomology `H^j(C) → H^j(D)` (commuting with `cohomX`). -/
def ChainMap.onCohom {C D : CyclicComplex K p} (φ : ChainMap C D) (j : ℤ) :
    C.Cohom j →ₗ[K] D.Cohom j :=
  let toKer : LinearMap.ker (C.d j) →ₗ[K] LinearMap.ker (D.d j) :=
    { toFun := fun v => ⟨φ.f j v.1, by
        have hv := v.2
        rw [LinearMap.mem_ker] at hv ⊢
        have hc := LinearMap.congr_fun (φ.comm_d j) v.1
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hv, map_zero]⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
  (C.imSub j).liftQ ((D.imSub j).mkQ.comp toKer)
    (by
      rintro ⟨v, hv⟩ ⟨u, hu⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨φ.f (j - 1) u, ?_⟩
      have hc := LinearMap.congr_fun (φ.comm_dPrev j) u
      simp only [LinearMap.comp_apply] at hc
      change D.dPrev j (φ.f (j - 1) u) = φ.f j v
      have hv_eq : C.dPrev j u = v := hu
      rw [hc, hv_eq])

lemma ChainMap.onCohom_comm_x {C D : CyclicComplex K p} (φ : ChainMap C D) (j : ℤ) :
    (D.cohomX j).comp (φ.onCohom j) = (φ.onCohom j).comp (C.cohomX j) := by
  apply LinearMap.ext; intro z
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective (C.imSub j) z
  have hv1 : φ.f j v ∈ LinearMap.ker (D.d j) := by
    rw [LinearMap.mem_ker]
    have hc := LinearMap.congr_fun (φ.comm_d j) v
    simp only [LinearMap.comp_apply] at hc
    rw [hc, LinearMap.mem_ker.mp hv, map_zero]
  have hv2 : φ.f j (C.x j v) ∈ LinearMap.ker (D.d j) := by
    rw [LinearMap.mem_ker]
    have hc := LinearMap.congr_fun (φ.comm_d j) (C.x j v)
    simp only [LinearMap.comp_apply] at hc
    rw [hc, LinearMap.mem_ker.mp (C.x_maps_ker j v hv), map_zero]
  change (Submodule.Quotient.mk (⟨D.x j (φ.f j v), D.x_maps_ker j _ hv1⟩ : LinearMap.ker (D.d j)) : D.Cohom j) =
    Submodule.Quotient.mk (⟨φ.f j (C.x j v), hv2⟩ : LinearMap.ker (D.d j))
  congr 1; apply Subtype.ext
  exact LinearMap.congr_fun (φ.comm_x j) v

/-- Equivariant chain homotopy `h : C^j → D^{j-1}` between `φ` and `ψ`:
`φ j - ψ j = dPrev j ∘ h j + castV ∘ h (j + 1) ∘ d j`. -/
structure ChainHomotopy {C D : CyclicComplex K p} (φ ψ : ChainMap C D) where
  h : ∀ j, C.V j →ₗ[K] D.V (j - 1)
  comm_x : ∀ j, (D.x (j - 1)).comp (h j) = (h j).comp (C.x j)
  homotopy : ∀ j v, φ.f j v - ψ.f j v =
    D.dPrev j (h j v) + D.castV (show j + 1 - 1 = j by omega) (h (j + 1) (C.d j v))

/-- A minimal bounded free `K[t]/(t^p)`-complex of ranks `β : ℤ → ℕ`:
`P^j = (Fin (β j) → Fin p → K)`, `x = freeCyclicShift`, `d_P(P^j) ⊆ t · P^{j+1}` (minimality),
and `β j = 0` outside a bounded interval `[lo, hi]`. -/
structure MinimalFreeModel (K : Type*) [Field K] (p : ℕ) where
  β : ℤ → ℕ
  lo : ℤ
  hi : ℤ
  bounded : ∀ j, j < lo ∨ hi < j → β j = 0
  d : ∀ j, (Fin (β j) → Fin p → K) →ₗ[K] (Fin (β (j + 1)) → Fin p → K)
  d_comp_d : ∀ j, (d (j + 1)).comp (d j) = 0
  d_comm_x : ∀ j, (d j).comp (freeCyclicShift K p (β j)) =
    (freeCyclicShift K p (β (j + 1))).comp (d j)
  minimal : ∀ j v, d j v ∈ LinearMap.range (freeCyclicShift K p (β (j + 1)))

abbrev MinimalFreeModel.toComplex (P : MinimalFreeModel K p) : CyclicComplex K p where
  V j := Fin (P.β j) → Fin p → K
  d := P.d
  d_comp_d := P.d_comp_d
  x j := freeCyclicShift K p (P.β j)
  x_pow j := freeCyclicShift_pow_self p (P.β j)
  d_comm_x := P.d_comm_x

/-- On a minimal free `K[t]/(t^p)`-model `P`, the differential vanishes identically on the
norm-image subcomplex `t^{p-1} P`. -/
lemma MinimalFreeModel.norm_diff_eq_zero (P : MinimalFreeModel K p) (hp : 1 ≤ p) (j : ℤ)
    (v : P.toComplex.V j) :
    P.d j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) v) = 0 := by
  have hcomm : ∀ n : ℕ, (P.d j).comp ((freeCyclicShift K p (P.β j)) ^ n) =
      ((freeCyclicShift K p (P.β (j + 1))) ^ n).comp (P.d j) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      apply LinearMap.ext; intro w
      simp only [LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]
      have h1 := LinearMap.congr_fun (P.d_comm_x j) (((freeCyclicShift K p (P.β j)) ^ m) w)
      have h2 := LinearMap.congr_fun ih w
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2]
  have heq := LinearMap.congr_fun (hcomm (p - 1)) v
  simp only [LinearMap.comp_apply] at heq
  rw [heq]
  obtain ⟨u, hu⟩ := P.minimal j v
  rw [← hu, ← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel hp, freeCyclicShift_pow_self]
  rfl

lemma MinimalFreeModel.norm_dPrev_eq_zero (P : MinimalFreeModel K p) (hp : 1 ≤ p) (j : ℤ)
    (v : P.toComplex.V (j - 1)) :
    P.toComplex.dPrev j (((P.toComplex.x (j - 1)) ^ (p - 1)) v) = 0 := by
  unfold dPrev
  simp only [LinearMap.comp_apply, P.norm_diff_eq_zero hp (j - 1) v, map_zero]

/-- **Theorem 4.1(c) (`der:family`(c))**: Minimal bounded free model bounds over `A = K[t]/(t^p)`. -/
theorem der_family_part_c (hp : 1 ≤ p)
    (D : CyclicComplex K p) (P : MinimalFreeModel K p)
    (i : ChainMap P.toComplex D) (r : ChainMap D P.toComplex)
    (hi_qis : ∀ j, Function.Bijective (i.onCohom j))
    (hret : ChainHomotopy
      { f := fun j => (r.f j).comp (i.f j)
        comm_d := fun j => by
          apply LinearMap.ext; intro v
          have h1 := LinearMap.congr_fun (r.comm_d j) (i.f j v)
          have h2 := LinearMap.congr_fun (i.comm_d j) v
          simp only [LinearMap.comp_apply] at h1 h2 ⊢
          rw [h1, h2]
        comm_x := fun j => by
          apply LinearMap.ext; intro v
          have h1 := LinearMap.congr_fun (r.comm_x j) (i.f j v)
          have h2 := LinearMap.congr_fun (i.comm_x j) v
          simp only [LinearMap.comp_apply] at h1 h2 ⊢
          rw [h1, h2] }
      { f := fun _ => LinearMap.id
        comm_d := fun _ => rfl
        comm_x := fun _ => rfl }) :
    (∀ j, Module.finrank K (LinearMap.ker (D.cohomX j)) ≤ P.β j ∧
      P.β j ≤ Module.finrank K (D.normSubcomplex.Cohom j)) ∧
    (∀ j, (D.x j) ^ (p - 1) = 0 → Subsingleton (D.Cohom j)) ∧
    (∀ d : ℤ, (∀ j < d, Subsingleton (D.Cohom j)) →
      (∀ j < d, P.β j = 0) ∧
      P.β d = Module.finrank K (LinearMap.ker (D.cohomX d))) := by
  have comm_pow : ∀ {C₁ C₂ : CyclicComplex K p} (φ : ChainMap C₁ C₂) (j : ℤ) (n : ℕ),
      ((C₂.x j) ^ n).comp (φ.f j) = (φ.f j).comp ((C₁.x j) ^ n) := by
    intro C₁ C₂ φ j n
    induction n with
    | zero => rfl
    | succ m ih =>
      apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]
      have h1 := LinearMap.congr_fun (φ.comm_x j) (((C₁.x j) ^ m) v)
      have h2 := LinearMap.congr_fun ih v
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h2, h1]
  have hker_eq : ∀ j,
      Module.finrank K (LinearMap.ker (D.cohomX j)) =
      Module.finrank K (LinearMap.ker (P.toComplex.cohomX j)) := by
    intro j
    let eH : P.toComplex.Cohom j ≃ₗ[K] D.Cohom j := LinearEquiv.ofBijective (i.onCohom j) (hi_qis j)
    let eKer : LinearMap.ker (P.toComplex.cohomX j) ≃ₗ[K] LinearMap.ker (D.cohomX j) :=
      { toFun := fun z => ⟨eH z.1, by
          rw [LinearMap.mem_ker]
          have hc := LinearMap.congr_fun (i.onCohom_comm_x j) z.1
          simp only [LinearMap.comp_apply] at hc
          change D.cohomX j (i.onCohom j z.1) = 0
          rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
        invFun := fun z => ⟨eH.symm z.1, by
          rw [LinearMap.mem_ker]
          apply eH.injective
          rw [map_zero]
          have hc := LinearMap.congr_fun (i.onCohom_comm_x j) (eH.symm z.1)
          simp only [LinearMap.comp_apply] at hc
          change i.onCohom j (P.toComplex.cohomX j (eH.symm z.1)) = 0
          rw [← hc]
          change D.cohomX j (eH (eH.symm z.1)) = 0
          rw [eH.apply_symm_apply, LinearMap.mem_ker.mp z.2]⟩
        left_inv := fun z => Subtype.ext (eH.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (eH.apply_symm_apply z.1)
        map_add' := fun _ _ => Subtype.ext (map_add eH _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eH _ _) }
    exact eKer.finrank_eq.symm
  have hlower : ∀ j, Module.finrank K (LinearMap.ker (D.cohomX j)) ≤ P.β j := by
    intro j
    rw [hker_eq j]
    have h1 := finrank_ker_quotient_le ((P.toComplex.x j).restrict (P.toComplex.x_maps_ker j))
      (P.toComplex.imSub j) (P.toComplex.x_maps_imSub j)
    have h2 := finrank_ker_restrict_le (P.toComplex.x j) (LinearMap.ker (P.toComplex.d j))
      (P.toComplex.x_maps_ker j)
    have h3 : Module.finrank K (LinearMap.ker (P.toComplex.x j)) = P.β j := by
      change Module.finrank K (LinearMap.ker (freeCyclicShift K p (P.β j))) = P.β j
      rw [ker_freeCyclicShift_eq_range_pow hp, finrank_range_freeCyclicShift_pow hp]
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hupper : ∀ j, P.β j ≤ Module.finrank K (D.normSubcomplex.Cohom j) := by
    intro j
    let emb : LinearMap.range ((freeCyclicShift K p (P.β j)) ^ (p - 1)) →ₗ[K]
        D.normSubcomplex.Cohom j :=
      { toFun := fun v =>
          Submodule.Quotient.mk ⟨⟨i.f j v.1, by
            obtain ⟨w, hw⟩ := v.2
            refine ⟨i.f j w, ?_⟩
            have hc := LinearMap.congr_fun (comm_pow i j (p - 1)) w
            simp only [LinearMap.comp_apply] at hc
            rw [hc, hw]⟩, by
            show D.normSubcomplex.d j ⟨i.f j v.1, _⟩ = 0
            apply Subtype.ext
            obtain ⟨w, hw⟩ := v.2
            have hc := LinearMap.congr_fun (i.comm_d j) v.1
            simp only [LinearMap.comp_apply] at hc
            change D.d j (i.f j v.1) = 0
            rw [hc, ← hw, P.norm_diff_eq_zero hp j w, map_zero]⟩
        map_add' := fun u v => by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext; apply Subtype.ext
          exact map_add (i.f j) u.1 v.1
        map_smul' := fun c v => by
          change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; apply Subtype.ext
          exact map_smul (i.f j) c v.1 }
    have hemb_inj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, ⟨w, rfl⟩⟩ hv0
      change Submodule.Quotient.mk _ = (0 : D.normSubcomplex.Cohom j) at hv0
      rw [Submodule.Quotient.mk_eq_zero] at hv0
      obtain ⟨u_sub, hd_eq⟩ := hv0
      obtain ⟨u, hu_eq⟩ := u_sub.2
      have hd_val : D.dPrev j (((D.x (j - 1)) ^ (p - 1)) u) =
          i.f j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) w) := by
        have hcast_val : ∀ {a b : ℤ} (hab : a = b) (z : D.normSubcomplex.V a),
            (D.normSubcomplex.castV hab z).1 = D.castV hab z.1 := by
          intro a b hab z; subst hab; rfl
        have hdprev_val : ∀ z : D.normSubcomplex.V (j - 1),
            (D.normSubcomplex.dPrev j z).1 = D.dPrev j z.1 := fun z =>
          hcast_val (show j - 1 + 1 = j by omega) (D.normSubcomplex.d (j - 1) z)
        have h1 : D.dPrev j u_sub.1 =
            i.f j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) w) :=
          (hdprev_val u_sub).symm.trans (congrArg Subtype.val hd_eq)
        rwa [← hu_eq] at h1
      have hcomm_h : ∀ (k : ℤ) (n : ℕ),
          ((P.toComplex.x (k - 1)) ^ n).comp (hret.h k) = (hret.h k).comp ((P.toComplex.x k) ^ n) := by
        intro k n
        induction n with
        | zero => rfl
        | succ m ih =>
          apply LinearMap.ext; intro z
          simp only [LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]
          have h1 := LinearMap.congr_fun (hret.comm_x k) (((P.toComplex.x k) ^ m) z)
          have h2 := LinearMap.congr_fun ih z
          simp only [LinearMap.comp_apply] at h1 h2
          rw [h2, h1]
      have h1 := hret.homotopy j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) w)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
      have hterm1 : P.toComplex.dPrev j (hret.h j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) w)) = 0 := by
        have hc := LinearMap.congr_fun (hcomm_h j (p - 1)) w
        simp only [LinearMap.comp_apply] at hc
        rw [← hc]
        exact P.norm_dPrev_eq_zero hp j (hret.h j w)
      have hterm2 : P.toComplex.castV (show j + 1 - 1 = j by omega)
          (hret.h (j + 1) (P.toComplex.d j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) w))) = 0 := by
        have hd0 : P.toComplex.d j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) w) = 0 :=
          P.norm_diff_eq_zero hp j w
        rw [hd0, map_zero, map_zero]
      have hlhs1 : r.f j (i.f j (((freeCyclicShift K p (P.β j)) ^ (p - 1)) w)) = 0 := by
        rw [← hd_val]
        have hcr := LinearMap.congr_fun (r.comm_dPrev j) (((D.x (j - 1)) ^ (p - 1)) u)
        simp only [LinearMap.comp_apply] at hcr
        rw [← hcr]
        have hcx := LinearMap.congr_fun (comm_pow r (j - 1) (p - 1)) u
        simp only [LinearMap.comp_apply] at hcx
        rw [← hcx]
        exact P.norm_dPrev_eq_zero hp j (r.f (j - 1) u)
      rw [hlhs1, hterm1, hterm2, zero_add, zero_sub, neg_eq_zero] at h1
      exact Subtype.ext h1
    have hle := LinearMap.finrank_le_finrank_of_injective hemb_inj
    rwa [finrank_range_freeCyclicShift_pow hp] at hle
  have hvanish : ∀ j, (D.x j) ^ (p - 1) = 0 → Subsingleton (D.Cohom j) := by
    intro j hx0
    have hnorm0 : Subsingleton (D.normSubcomplex.Cohom j) := by
      have hV0 : Subsingleton (D.normSubcomplex.V j) := by
        refine ⟨fun a b => ?_⟩
        apply Subtype.ext
        obtain ⟨u, hu⟩ := a.2
        obtain ⟨v, hv⟩ := b.2
        rw [← hu, ← hv, hx0]; rfl
      refine ⟨fun a b => ?_⟩
      obtain ⟨⟨a', _⟩, rfl⟩ := Submodule.Quotient.mk_surjective (D.normSubcomplex.imSub j) a
      obtain ⟨⟨b', _⟩, rfl⟩ := Submodule.Quotient.mk_surjective (D.normSubcomplex.imSub j) b
      congr 1; apply Subtype.ext; exact Subsingleton.elim a' b'
    have hdim_norm : Module.finrank K (D.normSubcomplex.Cohom j) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hker0 : Module.finrank K (LinearMap.ker (D.cohomX j)) = 0 := by
      have h1 := hlower j
      have h2 := hupper j
      omega
    have hker_bot : LinearMap.ker (D.cohomX j) = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    exact subsingleton_of_nilpotent_ker_eq_bot (D.cohomX j) (D.cohomX_pow_self j) hker_bot
  have hleast : ∀ d : ℤ, (∀ j < d, Subsingleton (D.Cohom j)) →
      (∀ j < d, P.β j = 0) ∧ P.β d = Module.finrank K (LinearMap.ker (D.cohomX d)) := by
    intro d hbelow
    have hbeta_zero : ∀ j < d, P.β j = 0 := by
      intro j hjd
      by_cases hlt_lo : j < P.lo
      · exact P.bounded j (Or.inl hlt_lo)
      · have hge_lo : P.lo ≤ j := not_lt.mp hlt_lo
        have hind : ∀ n : ℕ, P.lo + n < d → P.β (P.lo + n) = 0 := by
          intro n
          induction n with
          | zero =>
            intro hlt_d
            have hprev : P.β (P.lo - 1) = 0 := P.bounded (P.lo - 1) (Or.inl (by omega))
            have _ : Subsingleton (D.Cohom P.lo) := hbelow P.lo (by simpa using hlt_d)
            have hsub_P : Subsingleton (P.toComplex.Cohom P.lo) :=
              ⟨fun a b => (hi_qis P.lo).1 (Subsingleton.elim _ _)⟩
            have hinj_soc : Function.Injective (fun v : LinearMap.range ((freeCyclicShift K p (P.β P.lo)) ^ (p - 1)) =>
                (Submodule.Quotient.mk ⟨v.1, by
                  rw [LinearMap.mem_ker]
                  obtain ⟨w, hw⟩ := v.2
                  rw [← hw]
                  exact P.norm_diff_eq_zero hp P.lo w⟩ : P.toComplex.Cohom P.lo)) := by
              intro a b hab
              have hsub : (⟨a.1, by rw [LinearMap.mem_ker]; obtain ⟨w, hw⟩ := a.2; rw [← hw]; exact P.norm_diff_eq_zero hp P.lo w⟩ :
                  LinearMap.ker (P.toComplex.d P.lo)) -
                  ⟨b.1, by rw [LinearMap.mem_ker]; obtain ⟨w, hw⟩ := b.2; rw [← hw]; exact P.norm_diff_eq_zero hp P.lo w⟩ ∈
                  P.toComplex.imSub P.lo := (Submodule.Quotient.eq _).mp hab
              obtain ⟨u, hu⟩ := hsub
              have hu0 : u = 0 := by funext α; exact Fin.elim0 (hprev ▸ α)
              rw [hu0, map_zero] at hu
              exact Subtype.ext (sub_eq_zero.mp hu.symm)
            have hsub_soc : Subsingleton (LinearMap.range ((freeCyclicShift K p (P.β P.lo)) ^ (p - 1))) :=
              ⟨fun a b => hinj_soc (Subsingleton.elim _ _)⟩
            have h0 : Module.finrank K (LinearMap.range ((freeCyclicShift K p (P.β P.lo)) ^ (p - 1))) = 0 :=
              Module.finrank_zero_of_subsingleton
            rw [finrank_range_freeCyclicShift_pow hp] at h0
            simpa using h0
          | succ m ih =>
            intro hlt_d
            have hprev : P.β (P.lo + (m + 1 : ℕ) - 1) = 0 := by
              have heq : P.lo + (m + 1 : ℕ) - 1 = P.lo + m := by omega
              rw [heq]; exact ih (by omega)
            have _ : Subsingleton (D.Cohom (P.lo + (m + 1 : ℕ))) := hbelow (P.lo + (m + 1 : ℕ)) hlt_d
            have hsub_P : Subsingleton (P.toComplex.Cohom (P.lo + (m + 1 : ℕ))) :=
              ⟨fun a b => (hi_qis _).1 (Subsingleton.elim _ _)⟩
            have hinj_soc : Function.Injective
                (fun v : LinearMap.range ((freeCyclicShift K p (P.β (P.lo + (m + 1 : ℕ)))) ^ (p - 1)) =>
                  (Submodule.Quotient.mk ⟨v.1, by
                    rw [LinearMap.mem_ker]
                    obtain ⟨w, hw⟩ := v.2
                    rw [← hw]
                    exact P.norm_diff_eq_zero hp _ w⟩ : P.toComplex.Cohom (P.lo + (m + 1 : ℕ)))) := by
              intro a b hab
              have hsub : (⟨a.1, by rw [LinearMap.mem_ker]; obtain ⟨w, hw⟩ := a.2; rw [← hw]; exact P.norm_diff_eq_zero hp _ w⟩ :
                  LinearMap.ker (P.toComplex.d (P.lo + (m + 1 : ℕ)))) -
                  ⟨b.1, by rw [LinearMap.mem_ker]; obtain ⟨w, hw⟩ := b.2; rw [← hw]; exact P.norm_diff_eq_zero hp _ w⟩ ∈
                  P.toComplex.imSub (P.lo + (m + 1 : ℕ)) := (Submodule.Quotient.eq _).mp hab
              obtain ⟨u, hu⟩ := hsub
              have hu0 : u = 0 := by funext α; exact Fin.elim0 (hprev ▸ α)
              rw [hu0, map_zero] at hu
              exact Subtype.ext (sub_eq_zero.mp hu.symm)
            have hsub_soc : Subsingleton (LinearMap.range ((freeCyclicShift K p (P.β (P.lo + (m + 1 : ℕ)))) ^ (p - 1))) :=
              ⟨fun a b => hinj_soc (Subsingleton.elim _ _)⟩
            have h0 : Module.finrank K (LinearMap.range ((freeCyclicShift K p (P.β (P.lo + (m + 1 : ℕ)))) ^ (p - 1))) = 0 :=
              Module.finrank_zero_of_subsingleton
            rwa [finrank_range_freeCyclicShift_pow hp] at h0
        have hj_eq : j = P.lo + (j - P.lo).toNat := by omega
        rw [hj_eq]
        exact hind (j - P.lo).toNat (by omega)
    refine ⟨hbeta_zero, le_antisymm ?_ (hlower d)⟩
    rw [hker_eq d]
    have hprev : P.β (d - 1) = 0 := hbeta_zero (d - 1) (by omega)
    let embSoc : LinearMap.range ((freeCyclicShift K p (P.β d)) ^ (p - 1)) →ₗ[K]
        LinearMap.ker (P.toComplex.cohomX d) :=
      { toFun := fun v => ⟨Submodule.Quotient.mk ⟨v.1, by
          rw [LinearMap.mem_ker]
          obtain ⟨w, hw⟩ := v.2
          rw [← hw]
          exact P.norm_diff_eq_zero hp d w⟩, by
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk (⟨freeCyclicShift K p (P.β d) v.1, _⟩ : LinearMap.ker (P.toComplex.d d)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨0, ?_⟩
          rw [map_zero]
          obtain ⟨w, hw⟩ := v.2
          have h0 : freeCyclicShift K p (P.β d) v.1 = 0 := by
            rw [← hw, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hp,
              freeCyclicShift_pow_self]
            rfl
          exact h0.symm⟩
        map_add' := fun a b => by
          apply Subtype.ext
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]; rfl
        map_smul' := fun c a => by
          apply Subtype.ext
          change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]; rfl }
    have hemb_inj : Function.Injective embSoc := by
      intro a b hab
      have h1 := congrArg Subtype.val hab
      have hsub := (Submodule.Quotient.eq (P.toComplex.imSub d)).mp h1
      obtain ⟨u, hu⟩ := hsub
      have hu0 : u = 0 := by funext α; exact Fin.elim0 (hprev ▸ α)
      rw [hu0, map_zero] at hu
      exact Subtype.ext (sub_eq_zero.mp hu.symm)
    have hle := LinearMap.finrank_le_finrank_of_injective hemb_inj
    rwa [finrank_range_freeCyclicShift_pow hp] at hle
  exact ⟨fun j => ⟨hlower j, hupper j⟩, hvanish, hleast⟩

end CyclicComplex

end Theorem41c

/-! ## Section 3: Lemma 5.1 (`rel:split`) — Minimal retraction and Frobenius duality -/

section LocalRetraction

/-- **Core retraction step of Lemma 5.1 (`rel:split`)**:
Let `Λ` be a commutative local ring with maximal ideal `𝔪 = IsLocalRing.maximalIdeal Λ`.
Any square matrix `M : Matrix (Fin n) (Fin n) Λ` congruent to the identity matrix modulo `𝔪`
has unit determinant (`IsUnit M.det`), hence is invertible over `Λ`. -/
theorem isUnit_det_of_congr_one_mod_maximalIdeal
    {Λ : Type*} [CommRing Λ] [IsLocalRing Λ] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) Λ)
    (hM : ∀ i j, M i j - (1 : Matrix (Fin n) (Fin n) Λ) i j ∈ IsLocalRing.maximalIdeal Λ) :
    IsUnit M.det := by
  let 𝔪 := IsLocalRing.maximalIdeal Λ
  let k := Λ ⧸ 𝔪
  let π : Λ →+* k := Ideal.Quotient.mk 𝔪
  have hmap : M.map π = (1 : Matrix (Fin n) (Fin n) k) := by
    ext i j
    simp only [Matrix.map_apply]
    have h0 : π (M i j - (1 : Matrix (Fin n) (Fin n) Λ) i j) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hM i j)
    rw [map_sub] at h0
    have heq := sub_eq_zero.mp h0
    rw [heq]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hdet_eq : π M.det = 1 := by
    rw [RingHom.map_det, show π.mapMatrix M = M.map π from rfl, hmap, Matrix.det_one]
  have hnot_mem : M.det ∉ 𝔪 := by
    intro hmem
    have h0 : π M.det = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [hdet_eq] at h0
    have _ : Nontrivial k := Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top
    exact one_ne_zero h0
  exact IsLocalRing.notMem_maximalIdeal.mp hnot_mem

/-- Truncated polynomial multiplication on `Λ = S[t]/(t^p)` modeled as `Fin p → S`. -/
def truncMul {S : Type*} [CommRing S] (p : ℕ) (a b : Fin p → S) : Fin p → S :=
  fun k => ∑ i : Fin p, if h : i.val ≤ k.val then a i * b ⟨k.val - i.val, by omega⟩ else 0

/-- **Frobenius algebra self-duality (`Λ ≅ Hom_S(Λ, S)` as `Λ`-modules)** used in Lemma 5.1
(`rel:split`): over any commutative ring `S` and `p ≥ 1`, the `(p - 1)`-th coefficient pairing
`(a, b) ↦ coeff_{p-1}(a * b)` is bijective and associative (`⟨a * b, c⟩ = ⟨a, b * c⟩`). -/
theorem frobenius_pairing_equiv (S : Type*) [CommRing S] (p : ℕ) (hp : 1 ≤ p) :
    let pair : (Fin p → S) →ₗ[S] ((Fin p → S) →ₗ[S] S) :=
      { toFun := fun a =>
          { toFun := fun b => truncMul p a b ⟨p - 1, by omega⟩
            map_add' := fun b₁ b₂ => by
              simp only [truncMul]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> simp [mul_add]
            map_smul' := fun c b => by
              simp only [truncMul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> simp [mul_left_comm] }
        map_add' := fun a₁ a₂ => by
          apply LinearMap.ext; intro b
          change truncMul p (a₁ + a₂) b ⟨p - 1, by omega⟩ =
            truncMul p a₁ b ⟨p - 1, by omega⟩ + truncMul p a₂ b ⟨p - 1, by omega⟩
          simp only [truncMul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp [add_mul]
        map_smul' := fun c a => by
          apply LinearMap.ext; intro b
          change truncMul p (c • a) b ⟨p - 1, by omega⟩ =
            c * truncMul p a b ⟨p - 1, by omega⟩
          simp only [truncMul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp [mul_assoc] }
    Function.Bijective pair ∧
    ∀ a b c : Fin p → S,
      pair (truncMul p a b) c = pair a (truncMul p b c) := by
  intro pair
  let inv : ((Fin p → S) →ₗ[S] S) → (Fin p → S) :=
    fun lam i => lam (Pi.single (M := fun _ : Fin p => S) ⟨p - 1 - i.val, by omega⟩ (1 : S))
  have hleft : Function.LeftInverse inv pair := by
    intro a
    ext i
    simp only [inv, pair, LinearMap.coe_mk, AddHom.coe_mk, truncMul]
    have hterm : ∀ j : Fin p,
        (if h : j.val ≤ p - 1 then
          a j * (Pi.single (M := fun _ : Fin p => S) (⟨p - 1 - i.val, by omega⟩ : Fin p) (1 : S))
            ⟨p - 1 - j.val, by omega⟩
        else 0) = if j = i then a i else 0 := by
      intro j
      have hj : j.val ≤ p - 1 := by omega
      simp only [hj, ↓reduceDIte, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : (⟨p - 1 - j.val, by omega⟩ : Fin p) ≠ ⟨p - 1 - i.val, by omega⟩ := by
          intro heq
          apply hji
          ext
          have := congrArg Fin.val heq
          dsimp at this
          omega
        simp [hne, hji]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
    simp
  have hright : Function.RightInverse inv pair := by
    intro lam
    apply LinearMap.ext; intro b
    have hb : b = ∑ j : Fin p, b j • Pi.single (M := fun _ : Fin p => S) j (1 : S) := by
      ext k; simp [Pi.single_apply]
    change truncMul p (inv lam) b ⟨p - 1, by omega⟩ = lam b
    simp only [truncMul, inv]
    conv_rhs => rw [hb, map_sum]
    simp only [map_smul, smul_eq_mul]
    let rev : Fin p ≃ Fin p :=
      { toFun := fun i => ⟨p - 1 - i.val, by omega⟩
        invFun := fun i => ⟨p - 1 - i.val, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun i => by ext; dsimp; omega }
    rw [← rev.sum_comp (fun j : Fin p => b j * lam (Pi.single (M := fun _ : Fin p => S) j (1 : S)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val ≤ p - 1 := by omega
    simp only [hi, ↓reduceDIte, rev, Equiv.coe_fn_mk]
    ring
  refine ⟨⟨hleft.injective, hright.surjective⟩, fun a b c => ?_⟩
  have hpair_apply : ∀ u v : Fin p → S,
      pair u v = ∑ x : Fin p, u x * v ⟨p - 1 - x.val, by omega⟩ := by
    intro u v
    change ∑ x : Fin p, (if h : x.val ≤ p - 1 then u x * v ⟨p - 1 - x.val, by omega⟩ else 0) = _
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : x.val ≤ p - 1 := by omega
    simp [hx]
  rw [hpair_apply, hpair_apply]
  dsimp only [truncMul]
  have hlhs : ∑ x : Fin p,
      (∑ i : Fin p, if h : i.val ≤ x.val then a i * b ⟨x.val - i.val, by omega⟩ else 0) *
        c ⟨p - 1 - x.val, by omega⟩ =
      ∑ i : Fin p, ∑ j : Fin p,
        if h : i.val + j.val ≤ p - 1 then
          a i * b j * c ⟨p - 1 - (i.val + j.val), by omega⟩
        else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∑ x : Fin p, (if h : i.val ≤ x.val then a i * b ⟨x.val - i.val, by omega⟩ else 0) *
          c ⟨p - 1 - x.val, by omega⟩) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin p => i.val ≤ x.val),
          a i * b ⟨x.val - i.val, by omega⟩ * c ⟨p - 1 - x.val, by omega⟩ by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp]
    rw [show (∑ j : Fin p, if h : i.val + j.val ≤ p - 1 then
          a i * b j * c ⟨p - 1 - (i.val + j.val), by omega⟩ else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin p => i.val + j.val ≤ p - 1),
          a i * b j * c ⟨p - 1 - (i.val + j.val), by omega⟩ by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl]
    refine Finset.sum_bij (fun x hx => (⟨x.val - i.val, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hv := congrArg Fin.val heq
      dsimp at hv
      ext; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨i.val + j.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext; dsimp; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      congr 2; ext; dsimp; omega
  have hrhs : ∑ i : Fin p,
      a i * (∑ j : Fin p, if h : j.val ≤ p - 1 - i.val then
        b j * c ⟨p - 1 - i.val - j.val, by omega⟩ else 0) =
      ∑ i : Fin p, ∑ j : Fin p,
        if h : i.val + j.val ≤ p - 1 then
          a i * b j * c ⟨p - 1 - (i.val + j.val), by omega⟩
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.val + j.val ≤ p - 1
    · have hj : j.val ≤ p - 1 - i.val := by omega
      simp only [hj, hij, ↓reduceDIte]
      have hidx : (⟨p - 1 - i.val - j.val, by omega⟩ : Fin p) =
          ⟨p - 1 - (i.val + j.val), by omega⟩ := by ext; dsimp; omega
      rw [hidx]; ring
    · have hj : ¬ (j.val ≤ p - 1 - i.val) := by omega
      simp [hj, hij]
  exact hlhs.trans hrhs.symm

end LocalRetraction

end CarlssonChow
