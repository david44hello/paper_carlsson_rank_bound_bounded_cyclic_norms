-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace CarlssonChow

/-! # Combinatorial, Exterior-Algebra, and Arithmetic Bounds (Sections 3 & 18)

This module formalizes:
1. **Theorem 3.1 (`choice:main`) minimax formula**: for any nondecreasing sequence `r` with
   `r 0 = 0` and any sequence `c` supported on `{1, …, M}`, the maximum total count `∑_{i=1}^M s_i`
   subject to `s_i ≤ c_i` and `∑_{j=1}^i s_j ≤ r_i` (`1 ≤ i ≤ M`) equals
   `σ = min_{0 ≤ i ≤ M} (r_i + ∑_{i < j ≤ M} c_j)`, achieved by the greedy cumulative counts
   `a_0 = 0, a_i = min(r_i, a_{i-1} + c_i)`.
2. **Exterior-algebra divisibility**: if a finite-dimensional `k`-vector space `M` is free over
   the exterior algebra `Λ(k^σ)`, then `2^σ ∣ dim_k M`.
3. **Section 18 arithmetic bounds (`M(B, p)`, `R(B)`, equations (18.1)–(18.3), and Theorem 18.1
   logarithmic norm-rank growth & threshold inequalities)**.
-/

/-! ## Section 1: Theorem 3.1 (`choice:main`) — Minimax formula -/

section MinimaxChoice

/-- Feasibility of a choice of letter counts `s : ℕ → ℕ` against degree heights `r` and
codimensions `c` up to top index `M`: `s i ≤ c i` and `∑_{j=1}^i s j ≤ r i` for `1 ≤ i ≤ M`. -/
def IsFeasibleChoice (r c s : ℕ → ℕ) (M : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ M → s i ≤ c i) ∧
  (∀ i, 1 ≤ i → i ≤ M → ∑ j ∈ Finset.Icc 1 i, s j ≤ r i)

/-- The minimax invariant `σ = min_{0 ≤ i ≤ M} (r_i + ∑_{i < j ≤ M} c_j)` of Theorem 3.1. -/
def choiceMinimax (r c : ℕ → ℕ) (M : ℕ) : ℕ :=
  (Finset.range (M + 1)).inf' (⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ : (Finset.range (M + 1)).Nonempty)
    (fun i => r i + ∑ j ∈ Finset.Ioc i M, c j)

/-- Greedy cumulative counts `a_0 = 0`, `a_{i+1} = min(r_{i+1}, a_i + c_{i+1})`. -/
def greedyCumul (r c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => min (r (i + 1)) (greedyCumul r c i + c (i + 1))

/-- Greedy per-degree counts `s_0 = 0`, `s_{i+1} = a_{i+1} - a_i`. -/
def greedyCounts (r c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => greedyCumul r c (i + 1) - greedyCumul r c i

lemma greedyCumul_le_r (r c : ℕ → ℕ) (hr0 : r 0 = 0) :
    ∀ k, greedyCumul r c k ≤ r k
  | 0 => by simp [greedyCumul, hr0]
  | k + 1 => min_le_left _ _

lemma greedyCumul_mono (r c : ℕ → ℕ) (hr0 : r 0 = 0) (hr_mono : Monotone r) :
    ∀ k, greedyCumul r c k ≤ greedyCumul r c (k + 1) := by
  intro k
  simp only [greedyCumul, le_min_iff]
  exact ⟨le_trans (greedyCumul_le_r r c hr0 k) (hr_mono (Nat.le_succ k)), Nat.le_add_right _ _⟩

lemma sum_greedyCounts (r c : ℕ → ℕ) (hr0 : r 0 = 0) (hr_mono : Monotone r) :
    ∀ k, ∑ j ∈ Finset.Icc 1 k, greedyCounts r c j = greedyCumul r c k := by
  intro k
  induction k with
  | zero => simp [greedyCumul]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hle := greedyCumul_mono r c hr0 hr_mono k
    simp only [greedyCounts]
    omega

lemma greedyCounts_feasible (r c : ℕ → ℕ) (hr0 : r 0 = 0) (hr_mono : Monotone r) (M : ℕ) :
    IsFeasibleChoice r c (greedyCounts r c) M := by
  constructor
  · intro i hi _
    cases i with
    | zero => omega
    | succ k =>
      simp only [greedyCounts, greedyCumul]
      have : min (r (k + 1)) (greedyCumul r c k + c (k + 1)) ≤ greedyCumul r c k + c (k + 1) :=
        min_le_right _ _
      omega
  · intro i _ _
    rw [sum_greedyCounts r c hr0 hr_mono i]
    exact greedyCumul_le_r r c hr0 i

/-- Inductive formula for `greedyCumul`: `a_k = min_{0 ≤ i ≤ k} (r_i + ∑_{i < j ≤ k} c_j)`. -/
lemma greedyCumul_eq_choiceMinimax (r c : ℕ → ℕ) (hr0 : r 0 = 0) :
    ∀ k, greedyCumul r c k = choiceMinimax r c k := by
  intro k
  induction k with
  | zero =>
    simp [greedyCumul, choiceMinimax, hr0]
  | succ k ih =>
    simp only [greedyCumul, ih, choiceMinimax]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i hi => ?_
      have hi' : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hik : i = k + 1
      · subst hik
        simp only [Finset.Ioc_self, Finset.sum_empty, add_zero]
        exact min_le_left _ _
      · have hik' : i ≤ k := by omega
        have hIoc : Finset.Ioc i (k + 1) = insert (k + 1) (Finset.Ioc i k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Ioc i k := by simp
        rw [hIoc, Finset.sum_insert hnot, ← add_assoc, add_comm (r i), add_assoc, add_comm (c (k + 1))]
        refine le_trans (min_le_right _ _) ?_
        have hinf : (Finset.range (k + 1)).inf'
            (⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ : (Finset.range (k + 1)).Nonempty)
            (fun j => r j + ∑ l ∈ Finset.Ioc j k, c l) ≤
            r i + ∑ l ∈ Finset.Ioc i k, c l :=
          Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
        omega
    · rw [le_min_iff]
      constructor
      · have hmem : k + 1 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.inf'_le (f := fun i => r i + ∑ j ∈ Finset.Ioc i (k + 1), c j) hmem
        exact le_trans hle (by simp)
      · -- Show `inf'_{i ≤ k+1} (...) ≤ (inf'_{i ≤ k} (...)) + c (k + 1)`
        obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf'
          (s := Finset.range (k + 1))
          (⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ : (Finset.range (k + 1)).Nonempty)
          (fun i => r i + ∑ j ∈ Finset.Ioc i k, c j)
        rw [hi₀_eq]
        have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
        have hmem : i₀ ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.inf'_le (f := fun i => r i + ∑ j ∈ Finset.Ioc i (k + 1), c j) hmem
        have hIoc : Finset.Ioc i₀ (k + 1) = insert (k + 1) (Finset.Ioc i₀ k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Ioc i₀ k := by simp
        rw [hIoc, Finset.sum_insert hnot] at hle
        omega

/-- **Theorem 3.1 (`choice:main`) minimax theorem**:
For any nondecreasing `r` with `r 0 = 0` and any `c`, `choiceMinimax r c M` is both:
1. An upper bound on `∑_{j=1}^M s_j` for every feasible choice `s`, and
2. Achieved by the feasible greedy choice `greedyCounts r c`. -/
theorem choice_main_minimax (r c : ℕ → ℕ) (hr0 : r 0 = 0) (hr_mono : Monotone r) (M : ℕ) :
    (∀ s, IsFeasibleChoice r c s M → ∑ j ∈ Finset.Icc 1 M, s j ≤ choiceMinimax r c M) ∧
    (IsFeasibleChoice r c (greedyCounts r c) M ∧
      ∑ j ∈ Finset.Icc 1 M, greedyCounts r c j = choiceMinimax r c M) := by
  refine ⟨?_, greedyCounts_feasible r c hr0 hr_mono M, ?_⟩
  · intro s ⟨hs_c, hs_r⟩
    unfold choiceMinimax
    refine Finset.le_inf' _ _ fun i hi => ?_
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpart : Finset.Icc 1 M = Finset.Icc 1 i ∪ Finset.Ioc i M := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hleft : ∑ j ∈ Finset.Icc 1 i, s j ≤ r i := by
      by_cases hi0 : i = 0
      · subst hi0; simp [hr0]
      · exact hs_r i (by omega) hiM
    have hright : ∑ j ∈ Finset.Ioc i M, s j ≤ ∑ j ∈ Finset.Ioc i M, c j :=
      Finset.sum_le_sum fun j hj => by
        simp only [Finset.mem_Ioc] at hj
        exact hs_c j (by omega) hj.2
    exact Nat.add_le_add hleft hright
  · rw [sum_greedyCounts r c hr0 hr_mono M, greedyCumul_eq_choiceMinimax r c hr0 M]

/-- Exterior-algebra divisibility (Theorem 3.1): if `M` is a free module over an exterior algebra
`A` of `k`-dimension `2^σ` (in particular `A = ExteriorAlgebra k (Fin σ → k)`), then
`2^σ ∣ Module.finrank k M`. -/
theorem two_pow_dvd_finrank_of_free_over_exterior
    {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [Module.Finite k A] [Module.Finite k M] [Module.Free A M]
    {σ : ℕ} (hA : Module.finrank k A = 2 ^ σ) :
    2 ^ σ ∣ Module.finrank k M := by
  have hA_nt : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank k A = 0 := Module.finrank_zero_of_subsingleton
    rw [h0] at hA
    exact absurd hA (ne_of_lt (by positivity))
  let ι := Module.Free.ChooseBasisIndex A M
  let bA : Module.Basis ι A M := Module.Free.chooseBasis A M
  have hbA_k : LinearIndependent k (fun i : ι => bA i) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hgA : ∑ j ∈ s, (algebraMap k A (g j)) • bA j = 0 := by
      simpa [algebraMap_smul] using hg
    have h0 : algebraMap k A (g i) = 0 :=
      linearIndependent_iff'.mp bA.linearIndependent s (fun j => algebraMap k A (g j)) hgA i hi
    exact RingHom.injective (algebraMap k A) (by simpa using h0)
  have hfin_ι : Finite ι := by
    have hlt : Cardinal.lift (Cardinal.mk ι) < Cardinal.aleph0 :=
      lt_of_le_of_lt hbA_k.cardinal_lift_le_rank
        (Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 k M))
    exact Cardinal.mk_lt_aleph0_iff.mp (Cardinal.lift_lt_aleph0.mp hlt)
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : M ≃ₗ[k] (ι → A) :=
    (bA.repr.trans (Finsupp.linearEquivFunOnFinite A A ι)).restrictScalars k
  have hdim : Module.finrank k M = Fintype.card ι * Module.finrank k A := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hA] at hdim
  exact ⟨Fintype.card ι, by rw [hdim, mul_comm]⟩

end MinimaxChoice

/-! ## Section 2: Section 18 (`bblock:sec`) arithmetic formulas and threshold inequalities -/

section BlockArithBounds

/-- The threshold `M(B, p) = 2 * max_{1 ≤ k ≤ B} C(B, k) p^{k-1}` of Section 18 (`bblock:sec`). -/
def blockBoundM (B p : ℕ) : ℕ :=
  2 * (Finset.Icc 1 B).sup (fun k => Nat.choose B k * p ^ (k - 1))

/-- The height threshold `R(B) = B + 7 + 2 * ⌊(B - 2)^2 / 4⌋` of Section 18 (`bblock:sec`). -/
def heightBoundR (B : ℕ) : ℕ :=
  B + 7 + 2 * ((B - 2) ^ 2 / 4)

/-- Whenever `1 ≤ B` and `B ≤ p`, the maximum in `M(B, p)` is attained at `k = B`,
so `M(B, p) = 2 * p ^ (B - 1)`. -/
theorem blockBoundM_eq_two_mul_pow {B p : ℕ} (hB : 1 ≤ B) (hBp : B ≤ p) :
    blockBoundM B p = 2 * p ^ (B - 1) := by
  unfold blockBoundM
  congr 1
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro k hk
    simp only [Finset.mem_Icc] at hk
    -- Show `Nat.choose B k * p ^ (k - 1) ≤ p ^ (B - 1)` by induction downwards from `B`!
    -- Even simpler: prove `∀ m ≤ B - 1`, `Nat.choose B (B - m) * p ^ (B - 1 - m) ≤ p ^ (B - 1)`
    -- using `(B - m) * choose B (B - m) ≤ B * choose B (B - m - 1)`? Wait:
    -- Directly: `choose B k * p ^ (k - 1) ≤ choose B (k + 1) * p ^ k` for `1 ≤ k < B`!
    have hstep : ∀ j, 1 ≤ j → j < B →
        Nat.choose B j * p ^ (j - 1) ≤ Nat.choose B (j + 1) * p ^ j := by
      intro j hj1 hjB
      have hsucc : Nat.choose B (j + 1) * (j + 1) = Nat.choose B j * (B - j) :=
        Nat.choose_succ_right_eq B j
      -- Since `j + 1 ≤ B ≤ p`, we have `choose B j * (j + 1) ≤ choose B j * p`... wait:
      -- `choose B j ≤ choose B j * (B - j) = choose B (j + 1) * (j + 1) ≤ choose B (j + 1) * p`!
      have h1 : Nat.choose B j ≤ Nat.choose B (j + 1) * p := by
        calc
          Nat.choose B j = Nat.choose B j * 1 := (mul_one _).symm
          _ ≤ Nat.choose B j * (B - j) := Nat.mul_le_mul_left _ (by omega)
          _ = Nat.choose B (j + 1) * (j + 1) := hsucc.symm
          _ ≤ Nat.choose B (j + 1) * p := Nat.mul_le_mul_left _ (by omega)
      calc
        Nat.choose B j * p ^ (j - 1)
            ≤ (Nat.choose B (j + 1) * p) * p ^ (j - 1) := Nat.mul_le_mul_right _ h1
        _ = Nat.choose B (j + 1) * (p * p ^ (j - 1)) := by ring
        _ = Nat.choose B (j + 1) * p ^ j := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
    have hmono : ∀ d, k + d ≤ B →
        Nat.choose B k * p ^ (k - 1) ≤ Nat.choose B (k + d) * p ^ (k + d - 1) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        calc
          Nat.choose B k * p ^ (k - 1)
              ≤ Nat.choose B (k + d) * p ^ (k + d - 1) := ih (by omega)
          _ ≤ Nat.choose B (k + d + 1) * p ^ (k + d) := hstep (k + d) (by omega) (by omega)
          _ = Nat.choose B (k + (d + 1)) * p ^ (k + (d + 1) - 1) := by
              have heq1 : k + d + 1 = k + (d + 1) := by omega
              have heq2 : k + d = k + (d + 1) - 1 := by omega
              rw [heq1, ← heq2]
    have h := hmono (B - k) (by omega)
    rw [Nat.add_sub_cancel' hk.2, Nat.choose_self, one_mul] at h
    exact h
  · have hmem : B ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hB, le_rfl⟩
    have hle := Finset.le_sup (f := fun k => Nat.choose B k * p ^ (k - 1)) hmem
    simpa [Nat.choose_self] using hle

/-- Specialization for `B = 3` (Theorem 18.1(c)): `M(3, p) = 2 p^2` for `p ≥ 3`, and `R(3) = 10`. -/
theorem blockBoundM_three {p : ℕ} (hp : 3 ≤ p) :
    blockBoundM 3 p = 2 * p ^ 2 ∧ heightBoundR 3 = 10 := by
  refine ⟨by simpa using blockBoundM_eq_two_mul_pow (B := 3) (by decide) hp, ?_⟩
  decide

/-- Equations (18.1), (18.2), (18.3) of Section 18 (`bblock:sec`): for every `B ≥ 3`,
`R(B)` dominates all three intermediate thresholds needed in Theorem 18.1(b). -/
theorem heightBoundR_inequalities {B : ℕ} (hB : 3 ≤ B) :
    B + 1 + (B + 1) ^ 2 / 4 ≤ heightBoundR B ∧
    B + 3 + B ^ 2 / 4 ≤ heightBoundR B ∧
    B + 5 + (B - 1) ^ 2 / 4 ≤ heightBoundR B := by
  unfold heightBoundR
  -- Prove via remainder mod 2 (`B = 2q` or `B = 2q + 1`), reducing all divisions to exact polynomials!
  rcases Nat.even_or_odd B with ⟨q, hq⟩ | ⟨q, hq⟩
  · subst hq
    have hq2 : 2 ≤ q := by omega
    have h1 : (q + q - 2) ^ 2 / 4 = (q - 1) ^ 2 := by
      rw [show q + q - 2 = 2 * (q - 1) by omega, mul_pow]
      norm_num
    have h2 : (q + q + 1) ^ 2 / 4 = q ^ 2 + q := by
      rw [show (q + q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 by ring]
      omega
    have h3 : (q + q) ^ 2 / 4 = q ^ 2 := by
      rw [show (q + q) ^ 2 = 4 * q ^ 2 by ring]
      omega
    have h4 : (q + q - 1) ^ 2 / 4 = (q - 1) ^ 2 + (q - 1) := by
      rw [show q + q - 1 = 2 * (q - 1) + 1 by omega,
        show (2 * (q - 1) + 1) ^ 2 = 4 * ((q - 1) ^ 2 + (q - 1)) + 1 by ring]
      omega
    rw [h1, h2, h3, h4]
    have hq_sub : q - 1 + 1 = q := by omega
    refine ⟨?_, ?_, ?_⟩ <;> { zify [hq2] at *; nlinarith [sq_nonneg ((q : ℤ) - 2), sq_nonneg ((q : ℤ) - 3)] }
  · subst hq
    have hq1 : 1 ≤ q := by omega
    have h1 : (2 * q + 1 - 2) ^ 2 / 4 = (q - 1) ^ 2 + (q - 1) := by
      rw [show 2 * q + 1 - 2 = 2 * (q - 1) + 1 by omega,
        show (2 * (q - 1) + 1) ^ 2 = 4 * ((q - 1) ^ 2 + (q - 1)) + 1 by ring]
      omega
    have h2 : (2 * q + 1 + 1) ^ 2 / 4 = (q + 1) ^ 2 := by
      rw [show (2 * q + 1 + 1) ^ 2 = 4 * (q + 1) ^ 2 by ring]
      omega
    have h3 : (2 * q + 1) ^ 2 / 4 = q ^ 2 + q := by
      rw [show (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 by ring]
      omega
    have h4 : (2 * q + 1 - 1) ^ 2 / 4 = q ^ 2 := by
      rw [show 2 * q + 1 - 1 = 2 * q by omega, show (2 * q) ^ 2 = 4 * q ^ 2 by ring]
      omega
    rw [h1, h2, h3, h4]
    refine ⟨?_, ?_, ?_⟩ <;> { zify [hq1] at *; nlinarith [sq_nonneg ((q : ℤ) - 2), sq_nonneg ((q : ℤ) - 1)] }

/-- The `k ≥ 3` case threshold in Theorem 18.1(b): for every `B ≥ 3`, `1 ≤ a ≤ B - 2`,
and `k ≤ B - a + 1`, we have `B + 2 * ⌊a^2 / 4⌋ + (2k + 1) ≤ R(B)`. -/
theorem heightBoundR_ge_k_ge_three {B a k : ℕ} (hB : 3 ≤ B) (ha1 : 1 ≤ a) (haB : a ≤ B - 2)
    (hk : k ≤ B - a + 1) :
    B + 2 * (a ^ 2 / 4) + (2 * k + 1) ≤ heightBoundR B := by
  unfold heightBoundR
  -- First replace `k` by `B - a + 1`: `2k + 1 ≤ 2(B - a) + 3`, so need
  -- `2 * (a^2 / 4) + 2 * (B - a) + 3 ≤ 7 + 2 * ((B - 2)^2 / 4)`,
  -- i.e. `(a^2 / 4) + (B - a) ≤ 2 + ((B - 2)^2 / 4)`.
  suffices h : a ^ 2 / 4 + (B - a) ≤ 2 + (B - 2) ^ 2 / 4 by omega
  -- Let `d = (B - 2) - a ≥ 0`, so `B - 2 = a + d` and `B - a = d + 2`.
  -- Need `a^2 / 4 + d ≤ (a + d)^2 / 4`, i.e., `a^2 / 4 + d ≤ (a^2 + 2ad + d^2) / 4`.
  -- Since `a ≥ 1`: `2 a d + d^2 ≥ 2 d + d^2`:
  -- wait: if `d = 0`, `a^2 / 4 ≤ a^2 / 4`!
  -- If `d = 1`: need `a^2 / 4 + 1 ≤ (a + 1)^2 / 4`? Check `a = 1, d = 1` (`B = 4, a = 1`):
  -- `1/4 + 1 = 1`, `(1+1)^2/4 = 1`! Check `a = 2, d = 1` (`B = 5, a = 2`):
  -- `4/4 + 1 = 2`, `9/4 = 2`! Check `a = 3, d = 1`: `9/4 + 1 = 3`, `16/4 = 4`!
  -- In general, for `a ≥ 1, d ≥ 1`, `4 * (a^2 / 4 + d) ≤ a^2 + 4 d ≤ a^2 + 2 a d + d^2`
  -- whenever `2 a + d ≥ 4` (which holds unless `a = 1, d = 1`, where `1/4 + 1 = 1 = 4/4`!).
  set d := B - 2 - a
  have hB2 : B - 2 = a + d := by omega
  have hBa : B - a = d + 2 := by omega
  rw [hB2, hBa]
  by_cases hd0 : d = 0
  · rw [hd0, add_zero]; omega
  · by_cases hsmall : a = 1 ∧ d = 1
    · rcases hsmall with ⟨ha_eq, hd_eq⟩; rw [ha_eq, hd_eq]; decide
    · have h4 : 4 * (a ^ 2 / 4 + d) ≤ (a + d) ^ 2 := by
        have hrem : 4 * (a ^ 2 / 4) ≤ a ^ 2 := Nat.mul_div_le (a ^ 2) 4
        have hcross : 4 * d ≤ 2 * a * d + d ^ 2 := by
          have hge4 : 4 ≤ 2 * a + d := by omega
          nlinarith
        nlinarith
      omega

/-- Exact integer forms of the logarithmic norm-rank growth inequalities in Theorem 18.1(a):
1. Symmetry: `2 * C(t_V, k) * p^{k-1} = 2 * C(t_V, a - 1) * p^{t_V - a}` when `k = t_V - a + 1`.
2. General logarithmic growth (`t_V > log_{p+1}(p(n+1)/2)`):
   `n + 1 ≤ 2 * C(t_V, k) * p^{k-1}` with `1 ≤ k ≤ t_V`, `p ≥ 1` implies `p * (n + 1) < 2 * (p + 1)^t_V`.
3. `a = 1` sharp growth (`t_V ≥ 1 + ⌈log_p((n+1)/2)⌉`):
   at `k = t_V`, `n + 1 ≤ 2 * p^(t_V - 1)`. -/
theorem norm_rank_log_growth {n p t_V a k : ℕ}
    (_hp : 1 ≤ p) (ha1 : 1 ≤ a) (hat : a ≤ t_V) (hk : k = t_V - a + 1)
    (hbound : n + 1 ≤ 2 * Nat.choose t_V k * p ^ (k - 1)) :
    2 * Nat.choose t_V k * p ^ (k - 1) = 2 * Nat.choose t_V (a - 1) * p ^ (t_V - a) ∧
    p * (n + 1) < 2 * (p + 1) ^ t_V ∧
    (a = 1 → n + 1 ≤ 2 * p ^ (t_V - 1)) := by
  have hk_pos : 1 ≤ k := by omega
  have hk_le : k ≤ t_V := by omega
  have hsymm : 2 * Nat.choose t_V k * p ^ (k - 1) =
      2 * Nat.choose t_V (a - 1) * p ^ (t_V - a) := by
    have hsub : t_V - k = a - 1 := by omega
    have hexp : k - 1 = t_V - a := by omega
    rw [← Nat.choose_symm hk_le, hsub, hexp]
  have hstrict : p * (n + 1) < 2 * (p + 1) ^ t_V := by
    -- By the binomial theorem, `(p + 1)^t_V = ∑_{j=0}^{t_V} C(t_V, j) p^j`,
    -- which strictly exceeds the single `k`-th term `C(t_V, k) p^k` because the `j = 0` term is `1` (`k ≥ 1`)!
    have hbinom : (p + 1) ^ t_V = ∑ j ∈ Finset.range (t_V + 1), p ^ j * Nat.choose t_V j := by
      have h := add_pow p 1 t_V
      simpa using h
    have h0_mem : 0 ∈ Finset.range (t_V + 1) := Finset.mem_range.mpr (by omega)
    have hk_mem : k ∈ Finset.range (t_V + 1) := Finset.mem_range.mpr (by omega)
    have h0k : (0 : ℕ) ≠ k := by omega
    have hsub_sum : p ^ 0 * Nat.choose t_V 0 + p ^ k * Nat.choose t_V k ≤
        ∑ j ∈ Finset.range (t_V + 1), p ^ j * Nat.choose t_V j := by
      have hpair : ({0, k} : Finset ℕ) ⊆ Finset.range (t_V + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun j => p ^ j * Nat.choose t_V j) hpair
      rw [Finset.sum_pair h0k] at hle
      exact hle
    rw [← hbinom] at hsub_sum
    simp only [pow_zero, Nat.choose_zero_right, mul_one] at hsub_sum
    have hpk : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    have h1 : p * (n + 1) ≤ 2 * (p ^ k * Nat.choose t_V k) := by
      calc
        p * (n + 1) ≤ p * (2 * Nat.choose t_V k * p ^ (k - 1)) := Nat.mul_le_mul_left p hbound
        _ = 2 * ((p * p ^ (k - 1)) * Nat.choose t_V k) := by ring
        _ = 2 * (p ^ k * Nat.choose t_V k) := by rw [hpk]
    omega
  have ha1_bound : a = 1 → n + 1 ≤ 2 * p ^ (t_V - 1) := by
    intro ha
    subst ha
    have hk_eq : k = t_V := by omega
    rw [hk_eq, Nat.choose_self, mul_one] at hbound
    exact hbound
  exact ⟨hsymm, hstrict, ha1_bound⟩

end BlockArithBounds

end CarlssonChow
