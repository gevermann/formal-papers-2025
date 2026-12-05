module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "General
   Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with
   Superiorization", arXiv:2507.00717, https://arxiv.org/abs/2507.00717. Original paper
   copyright (c) 2025 Kay Barshad, Yair Censor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00717.CoherenceAndStability
public import Papers.arxiv_2507_00717.Prelims
public import Papers.arxiv_2507_00717.RegularityAndShrinking

import PaperLib.Optimization.MonotoneOperator.Perturbation

/-!
# General Dynamic String-Averaging (GDSA): Convergence and Bounded Perturbations Resilience

Formalization of Section 4 (Subsections 4.1–4.2, lines 1099–1476, excluding the simultaneous
projection example) of Kay Barshad and Yair Censor, *"General Perturbation Resilient Dynamic
String-Averaging for Inconsistent Problems with Superiorization"* (`arXiv:2507.00717`) under
standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_00717`:

- Set-theoretic limit superior and $\limsup$-admissibility: `limsupSet`, `limsupSet_def`,
  `mem_limsupSet_iff`, `limsupSet_shift`, `limsupSet_singleton_iff`, `IsLimsupAdmissible`,
  `isLimsupAdmissible_def`, `isLimsupAdmissible_iff`, `isLimsupAdmissible_shift`,
  `gdsaWeightRep`, `gdsaWeightRep_def`, `finite_range_gdsaOp_of_finite_range_weights`,
  `exists_shift_isLimsupAdmissible_of_finite_range`.
- GDSA parameters, operators, fixed-point sets, and fitness: `maxStringLen`,
  `maxStringLen_def`, `one_le_maxStringLen`, `le_maxStringLen`, `rhoFamily`, `rhoFamily_def`,
  `rhoFamily_nonneg`, `rhoFamily_le_one`, `rhoFamily_le_div`, `stringOp`, `stringOp_def`,
  `stringOp_apply`, `gdsaOp`, `gdsaOp_def`, `gdsaOp_apply`, `lipschitzWith_one_gdsaOp`,
  `clusterOps`, `clusterOps_def`, `mem_clusterOps_iff`, `clusterOps_shift`, `fixedSet`,
  `fixedSet_def`, `mem_fixedSet_iff`, `clusterFixedSet`, `clusterFixedSet_def`,
  `mem_clusterFixedSet_iff`, `clusterFixedSet_shift`,
  `isClosed_clusterFixedSet_of_lipschitzWith_one`,
  `clusterFixedSet_eq_fixedSet_of_isLimsupAdmissible`, `IsFit`, `isFit_def`, `isFit_iff`,
  `IsGDSASeq`, `isGDSASeq_def`, `isGDSASeq_iff`, `exists_isGDSASeq`.
- Strong coherence and output-operator relaxation:
  `isStronglyCoherent_gdsaOp_of_isLimsupAdmissible`,
  `exists_firmlyNonexpansive_gdsaOp_relax`,
  `isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp`.
- Main GDSA convergence and bounded perturbations resilience theorems: `gdsa_weak_conv`,
  `gdsa_fejer_monotone_step`, `gdsa_strong_conv`, `gdsa_weak_bpr`, `gdsa_strong_bpr`.
- Tail-shifted, special-parameter, and finite-dimensional corollaries:
  `gdsa_tail_shift_weak_conv`, `gdsa_tail_shift_fejer_step`, `gdsa_tail_shift_strong_conv`,
  `gdsa_tail_shift_weak_bpr`, `gdsa_tail_shift_strong_bpr`, `gdsa_rhoFamily_eq_one`,
  `gdsa_rhoFamily_eq_zero`, `gdsa_finiteDimensional_strong_conv`,
  `gdsa_finiteDimensional_strong_bpr`.

## Source correspondence

Anchored to `GDSA_revised-JOTA-150625.tex`, Section 4 (lines 1099–1476, excluding Example 4.10):

- Subsection 4.1 (lines 1108–1184):
  - Set limit superior (line 1112): `limsupSet`, `limsupSet_def`, `mem_limsupSet_iff`,
    `limsupSet_singleton_iff`.
  - Setting parameters and operators (lines 1114–1146): `maxStringLen`, `rhoFamily`, `stringOp`,
    `gdsaOp`, `clusterOps`, `fixedSet`, `clusterFixedSet`, `IsFit`.
  - Definition 4.2 (lines 1160–1167): `IsLimsupAdmissible`.
  - Remark 4.3 (lines 1169–1174): `limsupSet_shift`,
    `isLimsupAdmissible_shift`.
  - Remark 4.4 (lines 1176–1184): `gdsaWeightRep`,
    `finite_range_gdsaOp_of_finite_range_weights`,
    `exists_shift_isLimsupAdmissible_of_finite_range`.
- Subsection 4.2 (lines 1187–1476):
  - Algorithm 4.5 (lines 1199–1210): `IsGDSASeq`, `exists_isGDSASeq`.
  - Lemma 4.6 (lines 1214–1244): `isStronglyCoherent_gdsaOp_of_isLimsupAdmissible`.
  - Lemma 4.7 (lines 1247–1295): `exists_firmlyNonexpansive_gdsaOp_relax`,
    `isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp`.
  - Theorem 4.8(i)–(iv) (lines 1306–1447): `gdsa_weak_conv`,
    `gdsa_fejer_monotone_step`, `gdsa_strong_conv`, `gdsa_weak_bpr`, `gdsa_strong_bpr`.
  - Remark 4.9(a)–(c) (lines 1450–1475): `gdsa_tail_shift_weak_conv`,
    `gdsa_tail_shift_fejer_step`, `gdsa_tail_shift_strong_conv`, `gdsa_tail_shift_weak_bpr`,
    `gdsa_tail_shift_strong_bpr`, `gdsa_rhoFamily_eq_one`, `gdsa_rhoFamily_eq_zero`,
    `gdsa_finiteDimensional_strong_conv`, `gdsa_finiteDimensional_strong_bpr`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_00717

/-! ### Limit Superior of Sets and $\limsup$-Admissibility -/

section LimsupAndAdmissibility

/-- The set-theoretic limit superior $\limsup_{k \to \infty} A_k :=
\bigcap_{n=0}^\infty \bigcup_{k=n}^\infty A_k$ of a sequence of sets $A : \mathbb{N} \to
\mathcal{P}(\alpha)$. -/
def limsupSet {α : Type*} (A : ℕ → Set α) : Set α :=
  ⋂ n : ℕ, ⋃ k ≥ n, A k

/-- Definitional equality for `limsupSet`. -/
theorem limsupSet_def {α : Type*} (A : ℕ → Set α) :
    limsupSet A = ⋂ n : ℕ, ⋃ k ≥ n, A k :=
  rfl

/-- Membership characterization for `limsupSet`: $x \in \limsup_{k \to \infty} A_k$ iff
for every $n \in \mathbb{N}$ there exists $k \ge n$ with $x \in A_k$. -/
@[simp, grind =]
theorem mem_limsupSet_iff {α : Type*} {A : ℕ → Set α} {x : α} :
    x ∈ limsupSet A ↔ ∀ n : ℕ, ∃ k ≥ n, x ∈ A k := by
  simp only [limsupSet, Set.mem_iInter, Set.mem_iUnion, exists_prop]

/-- Shifting a sequence of sets by any $k_0 \in \mathbb{N}$ preserves its limit superior:
$\limsup_{k \to \infty} A_{k_0 + k} = \limsup_{k \to \infty} A_k$. -/
theorem limsupSet_shift {α : Type*} (A : ℕ → Set α) (k₀ : ℕ) :
    limsupSet (fun k ↦ A (k₀ + k)) = limsupSet A := by
  ext x
  simp only [mem_limsupSet_iff]
  constructor
  · intro h n
    obtain ⟨k, hk, hxk⟩ := h n
    exact ⟨k₀ + k, by omega, hxk⟩
  · intro h n
    obtain ⟨k, hk, hxk⟩ := h (k₀ + n)
    refine ⟨k - k₀, by omega, ?_⟩
    rwa [Nat.add_sub_of_le (by omega)]

/-- Membership in the limit superior of singleton sets $\{T_k\}_{k=0}^\infty$:
$S \in \limsup_{k \to \infty} \{T_k\}$ iff $T_k = S$ for arbitrarily large $k$. -/
theorem limsupSet_singleton_iff {α : Type*} {T : ℕ → α} {x : α} :
    x ∈ limsupSet (fun k ↦ ({T k} : Set α)) ↔ ∀ n : ℕ, ∃ k ≥ n, T k = x := by
  simp only [mem_limsupSet_iff, Set.mem_singleton_iff, eq_comm]

/-- A sequence $T : \mathbb{N} \to \alpha$ is *$\limsup$-admissible* if every term $T_k$
belongs to $\limsup_{n \to \infty} \{T_n\}$ and every $S \in \limsup_{n \to \infty} \{T_n\}$
recurs within bounded windows $[k, k + M)$ for some $M > 0$. -/
def IsLimsupAdmissible {α : Type*} (T : ℕ → α) : Prop :=
  (∀ k : ℕ, T k ∈ limsupSet (fun n ↦ ({T n} : Set α))) ∧
    ∀ S ∈ limsupSet (fun n ↦ ({T n} : Set α)),
      ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), T n = S

/-- Definitional equality for `IsLimsupAdmissible`. -/
theorem isLimsupAdmissible_def {α : Type*} (T : ℕ → α) :
    IsLimsupAdmissible T =
      ((∀ k : ℕ, T k ∈ limsupSet (fun n ↦ ({T n} : Set α))) ∧
        ∀ S ∈ limsupSet (fun n ↦ ({T n} : Set α)),
          ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), T n = S) :=
  rfl

/-- Characterization of `IsLimsupAdmissible`. -/
@[simp, grind =]
theorem isLimsupAdmissible_iff {α : Type*} {T : ℕ → α} :
    IsLimsupAdmissible T ↔
      (∀ k : ℕ, T k ∈ limsupSet (fun n ↦ ({T n} : Set α))) ∧
        ∀ S ∈ limsupSet (fun n ↦ ({T n} : Set α)),
          ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), T n = S :=
  Iff.rfl

/-- Shifting a $\limsup$-admissible sequence by any $k_0 \in \mathbb{N}$ yields a
$\limsup$-admissible sequence. -/
theorem isLimsupAdmissible_shift {α : Type*} {T : ℕ → α}
    (hT : IsLimsupAdmissible T) (k₀ : ℕ) :
    IsLimsupAdmissible (fun k ↦ T (k₀ + k)) := by
  have hlim : limsupSet (fun k ↦ ({T (k₀ + k)} : Set α)) =
      limsupSet (fun k ↦ ({T k} : Set α)) :=
    limsupSet_shift (fun k ↦ ({T k} : Set α)) k₀
  rw [isLimsupAdmissible_iff, hlim]
  refine ⟨fun k ↦ hT.1 (k₀ + k), fun S hS ↦ ?_⟩
  obtain ⟨M, hM, hcov⟩ := hT.2 S hS
  refine ⟨M, hM, fun k ↦ ?_⟩
  obtain ⟨n, ⟨hn1, hn2⟩, hn_eq⟩ := hcov (k₀ + k)
  refine ⟨n - k₀, ⟨by omega, by omega⟩, ?_⟩
  rwa [Nat.add_sub_of_le (by omega)]

/-- For any finite-range sequence $T : \mathbb{N} \to \alpha$, if every cluster value in
$\limsup_{n \to \infty} \{T_n\}$ recurs within bounded gaps, then some shifted tail
$k \mapsto T(k_0 + k)$ is $\limsup$-admissible. -/
theorem exists_shift_isLimsupAdmissible_of_finite_range {α : Type*} {T : ℕ → α}
    (hfin : (Set.range T).Finite)
    (hcov : ∀ S ∈ limsupSet (fun n ↦ ({T n} : Set α)),
      ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), T n = S) :
    ∃ k₀ : ℕ, IsLimsupAdmissible (fun k ↦ T (k₀ + k)) := by
  classical
  let L : Set α := limsupSet (fun n ↦ ({T n} : Set α))
  let B : Set α := Set.range T \ L
  have hB_fin : B.Finite := hfin.sdiff
  have hB_bound : ∀ y ∈ B, ∃ N : ℕ, ∀ k ≥ N, T k ≠ y := by
    intro y hy
    have hnot : y ∉ L := hy.2
    rw [limsupSet_singleton_iff] at hnot
    push Not at hnot
    exact hnot
  choose N hN using fun y : B ↦ hB_bound y.1 y.2
  let k₀ : ℕ := hB_fin.toFinset.attach.sup fun y ↦ N ⟨y.1, hB_fin.mem_toFinset.mp y.2⟩
  have hk₀_spec : ∀ k ≥ k₀, T k ∈ L := by
    intro k hk
    by_contra hnot
    have hk_B : T k ∈ B := ⟨Set.mem_range_self k, hnot⟩
    have hk_fin : T k ∈ hB_fin.toFinset := hB_fin.mem_toFinset.mpr hk_B
    have hle : N ⟨T k, hk_B⟩ ≤ k₀ :=
      Finset.le_sup (f := fun y : hB_fin.toFinset ↦ N ⟨y.1, hB_fin.mem_toFinset.mp y.2⟩)
        (Finset.mem_attach _ ⟨T k, hk_fin⟩)
    exact hN ⟨T k, hk_B⟩ k (hle.trans hk) rfl
  refine ⟨k₀, ?_⟩
  have hlim : limsupSet (fun k ↦ ({T (k₀ + k)} : Set α)) = L :=
    limsupSet_shift (fun k ↦ ({T k} : Set α)) k₀
  rw [isLimsupAdmissible_iff, hlim]
  refine ⟨fun k ↦ hk₀_spec (k₀ + k) (Nat.le_add_right k₀ k), fun S hS ↦ ?_⟩
  obtain ⟨M, hM, hScov⟩ := hcov S hS
  refine ⟨M, hM, fun k ↦ ?_⟩
  obtain ⟨n, ⟨hn1, hn2⟩, hn_eq⟩ := hScov (k₀ + k)
  refine ⟨n - k₀, ⟨by omega, by omega⟩, ?_⟩
  rwa [Nat.add_sub_of_le (by omega)]

end LimsupAndAdmissibility

/-! ### GDSA Parameters, Operators, Fixed-Point Sets, and Finite-Range Weights -/

section GDSADefinitions

/-- Maximum string length $\mathcal{M} := \sup_{k \in \mathbb{N}} q_k$ of a sequence of string
lengths $q : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def maxStringLen (q : ℕ → ℕ) : ℕ :=
  sSup (Set.range q)

/-- Definitional equality for `maxStringLen`. -/
theorem maxStringLen_def (q : ℕ → ℕ) :
    maxStringLen q = sSup (Set.range q) :=
  rfl

/-- Every string length $q_k$ is bounded above by `maxStringLen q` whenever `Set.range q` is
bounded above. -/
theorem le_maxStringLen {q : ℕ → ℕ} (hq_bdd : BddAbove (Set.range q)) (k : ℕ) :
    q k ≤ maxStringLen q :=
  le_csSup hq_bdd (Set.mem_range_self k)

/-- If $1 \le q_k$ for all $k$ and `Set.range q` is bounded above, then
$1 \le \mathrm{maxStringLen}(q)$. -/
theorem one_le_maxStringLen {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k)
    (hq_bdd : BddAbove (Set.range q)) :
    1 ≤ maxStringLen q :=
  (hq_pos 0).trans (le_maxStringLen hq_bdd 0)

/-- The strong nonexpansiveness parameter
$\rho_{\{U_i\}_{i=1}^m} := \min\bigl\{ M^{-1} \min_{i} (2 - \alpha_i)\alpha_i^{-1},\; 1 \bigr\}$
associated with a nonempty finite family ($0 < m$) of $\alpha_i$-relaxed firmly nonexpansive
operators and maximum string length $M$. -/
noncomputable def rhoFamily (M : ℕ) {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) : ℝ :=
  min ((M : ℝ)⁻¹ * Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (2 - α i) / α i)) 1

/-- Definitional equality for `rhoFamily`. -/
theorem rhoFamily_def (M : ℕ) {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) :
    rhoFamily M hm α =
      min ((M : ℝ)⁻¹ *
        Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (2 - α i) / α i)) 1 :=
  rfl

/-- Whenever $\alpha_i \in (0, 2]$ for all $i$, `rhoFamily M hm α` is nonnegative. -/
theorem rhoFamily_nonneg (M : ℕ) {m : ℕ} (hm : 0 < m) {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2) :
    0 ≤ rhoFamily M hm α := by
  rw [rhoFamily_def]
  refine le_min (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) ?_) zero_le_one
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  exact div_nonneg (sub_nonneg.mpr (hα i).2) (hα i).1.le

/-- `rhoFamily M hm α` is bounded above by $1$. -/
theorem rhoFamily_le_one (M : ℕ) {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) :
    rhoFamily M hm α ≤ 1 :=
  min_le_right _ _

/-- For every index $i$, `rhoFamily M hm α` is bounded above by
$M^{-1} (2 - \alpha_i)\alpha_i^{-1}$. -/
theorem rhoFamily_le_div (M : ℕ) {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) (i : Fin m) :
    rhoFamily M hm α ≤ (M : ℝ)⁻¹ * ((2 - α i) / α i) := by
  rw [rhoFamily_def]
  refine (min_le_left _ _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.inf'_le (fun j ↦ (2 - α j) / α j) (Finset.mem_univ i))
    (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- The string operator $V[t] := U_{t(len - 1)} \circ \dots \circ U_{t(0)}$ associated with a
finite string $t : \mathrm{Fin}(len) \to \mathrm{Fin}(m)$. -/
def stringOp {H : Type*} {m : ℕ} (U : Fin m → H → H) {len : ℕ} (t : Fin len → Fin m) : H → H :=
  compFin (fun j ↦ U (t j))

/-- Definitional equality for `stringOp`. -/
theorem stringOp_def {H : Type*} {m : ℕ} (U : Fin m → H → H) {len : ℕ}
    (t : Fin len → Fin m) :
    stringOp U t = compFin (fun j ↦ U (t j)) :=
  rfl

/-- Pointwise evaluation formula for `stringOp`. -/
theorem stringOp_apply {H : Type*} {m : ℕ} (U : Fin m → H → H) {len : ℕ}
    (t : Fin len → Fin m) (x : H) :
    stringOp U t x = compFin (fun j ↦ U (t j)) x :=
  rfl

/-- Every string operator formed from $1$-Lipschitz operators is $1$-Lipschitz. -/
private lemma lipschitzWith_one_stringOp {H : Type*} [PseudoMetricSpace H] {m : ℕ}
    {U : Fin m → H → H} (hU : ∀ i, LipschitzWith 1 (U i)) {len : ℕ}
    (t : Fin len → Fin m) :
    LipschitzWith 1 (stringOp U t) :=
  lipschitzWith_one_compFin fun j ↦ hU (t j)

/-- The dynamic string-averaging operator
$T_{(\Omega_k, \omega_k)}(x) := \sum_{t \in \Omega_k} \omega_k(t) V_k[t](x)$ at step $k$. -/
def gdsaOp {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k : ℕ) (x : H) : H :=
  ∑ t ∈ Ω k, ω k t • stringOp U t x

/-- Definitional equality for `gdsaOp`. -/
theorem gdsaOp_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k : ℕ) :
    gdsaOp U q Ω ω k = fun x ↦ ∑ t ∈ Ω k, ω k t • stringOp U t x :=
  rfl

/-- Pointwise evaluation formula for `gdsaOp`. -/
@[simp, grind =]
theorem gdsaOp_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k : ℕ) (x : H) :
    gdsaOp U q Ω ω k x = ∑ t ∈ Ω k, ω k t • stringOp U t x :=
  rfl

/-- Every dynamic string-averaging operator `gdsaOp U q Ω ω k` formed from $1$-Lipschitz base
operators with nonnegative weights summing to $1$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_gdsaOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ}
    {U : Fin m → H → H} (hU : ∀ i, LipschitzWith 1 (U i))
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} (k : ℕ)
    (hω_nonneg : ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∑ t ∈ Ω k, ω k t = 1) :
    LipschitzWith 1 (gdsaOp U q Ω ω k) :=
  MonotoneOperator.lipschitzWith_one_sum_smul hω_nonneg hω_sum
    fun t _ ↦ lipschitzWith_one_stringOp hU t

/-- Dependent triple packaging the string length $q_k$, string set $\Omega_k$, and
zero-extended weight function of step $k$ for finite-range comparison. -/
def gdsaWeightRep (m : ℕ) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k : ℕ) :
    (d : ℕ) × Finset (Fin d → Fin m) × ((Fin d → Fin m) → ℝ) :=
  ⟨q k, Ω k, fun t ↦ if t ∈ Ω k then ω k t else 0⟩

/-- Definitional equality for `gdsaWeightRep`. -/
theorem gdsaWeightRep_def (m : ℕ) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k : ℕ) :
    gdsaWeightRep m q Ω ω k = ⟨q k, Ω k, fun t ↦ if t ∈ Ω k then ω k t else 0⟩ :=
  rfl

/-- If the sequence of string sets and zero-extended weights attains only finitely many values,
then the operator sequence `gdsaOp U q Ω ω` also attains only finitely many values. -/
theorem finite_range_gdsaOp_of_finite_range_weights {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {m : ℕ} (U : Fin m → H → H) {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hfin : (Set.range (gdsaWeightRep m q Ω ω)).Finite) :
    (Set.range (gdsaOp U q Ω ω)).Finite := by
  classical
  let eval : ((d : ℕ) × Finset (Fin d → Fin m) × ((Fin d → Fin m) → ℝ)) → (H → H) :=
    fun ⟨_, s, w⟩ x ↦ ∑ t ∈ s, w t • stringOp U t x
  have hsub : Set.range (gdsaOp U q Ω ω) ⊆ eval '' Set.range (gdsaWeightRep m q Ω ω) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨gdsaWeightRep m q Ω ω k, Set.mem_range_self k, ?_⟩
    funext x
    change ∑ t ∈ Ω k, (if t ∈ Ω k then ω k t else 0) • stringOp U t x = gdsaOp U q Ω ω k x
    rw [gdsaOp_apply]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [ite_eq_left ht]
  exact (hfin.image eval).subset hsub

/-- The cluster operator set $I := \limsup_{k \to \infty} \{T_{(\Omega_k, \omega_k)}\}$. -/
def clusterOps {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) : Set (H → H) :=
  limsupSet (fun k ↦ {gdsaOp U q Ω ω k})

/-- Definitional equality for `clusterOps`. -/
theorem clusterOps_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) :
    clusterOps U q Ω ω = limsupSet (fun k ↦ {gdsaOp U q Ω ω k}) :=
  rfl

/-- Membership characterization for `clusterOps`. -/
theorem mem_clusterOps_iff {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {T : H → H} :
    T ∈ clusterOps U q Ω ω ↔ ∀ n : ℕ, ∃ k ≥ n, gdsaOp U q Ω ω k = T :=
  limsupSet_singleton_iff

/-- Shifting the GDSA sequence by $k_0$ preserves `clusterOps`. -/
theorem clusterOps_shift {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k₀ : ℕ) :
    clusterOps U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k)) (fun k ↦ ω (k₀ + k)) =
      clusterOps U q Ω ω :=
  limsupSet_shift (fun k ↦ ({gdsaOp U q Ω ω k} : Set (H → H))) k₀

/-- The common fixed-point set $F := \bigcap_{k=0}^\infty \mathrm{Fix}(T_{(\Omega_k, \omega_k)})$.
-/
def fixedSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) : Set H :=
  ⋂ k : ℕ, Function.fixedPoints (gdsaOp U q Ω ω k)

/-- Definitional equality for `fixedSet`. -/
theorem fixedSet_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) :
    fixedSet U q Ω ω = ⋂ k : ℕ, Function.fixedPoints (gdsaOp U q Ω ω k) :=
  rfl

/-- Membership characterization for `fixedSet`. -/
theorem mem_fixedSet_iff {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {x : H} :
    x ∈ fixedSet U q Ω ω ↔ ∀ k : ℕ, gdsaOp U q Ω ω k x = x := by
  simp only [fixedSet, Set.mem_iInter, Function.mem_fixedPoints_iff]

/-- The target common fixed-point set $C := \bigcap_{T \in I} \mathrm{Fix}(T)$ of cluster
operators. -/
def clusterFixedSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) : Set H :=
  ⋂ T ∈ clusterOps U q Ω ω, Function.fixedPoints T

/-- Definitional equality for `clusterFixedSet`. -/
theorem clusterFixedSet_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) :
    clusterFixedSet U q Ω ω = ⋂ T ∈ clusterOps U q Ω ω, Function.fixedPoints T :=
  rfl

/-- Membership characterization for `clusterFixedSet`. -/
theorem mem_clusterFixedSet_iff {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {x : H} :
    x ∈ clusterFixedSet U q Ω ω ↔ ∀ T ∈ clusterOps U q Ω ω, T x = x := by
  simp only [clusterFixedSet, Set.mem_iInter, Function.mem_fixedPoints_iff]

/-- Shifting the GDSA sequence by $k_0$ preserves `clusterFixedSet`. -/
theorem clusterFixedSet_shift {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k₀ : ℕ) :
    clusterFixedSet U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k)) (fun k ↦ ω (k₀ + k)) =
      clusterFixedSet U q Ω ω := by
  simp only [clusterFixedSet_def, clusterOps_shift]

/-- When all base operators $U_i$ are $1$-Lipschitz and the weights are nonnegative and sum to
$1$, `clusterFixedSet U q Ω ω` is closed. -/
theorem isClosed_clusterFixedSet_of_lipschitzWith_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {m : ℕ} {U : Fin m → H → H} (hU : ∀ i, LipschitzWith 1 (U i))
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1) :
    IsClosed (clusterFixedSet U q Ω ω) := by
  refine isClosed_biInter fun T hT ↦ ?_
  obtain ⟨k, -, hk⟩ := mem_clusterOps_iff.mp hT 0
  have hT_lip : LipschitzWith 1 T := by
    rw [← hk]
    exact lipschitzWith_one_gdsaOp hU k (hω_nonneg k) (hω_sum k)
  exact isClosed_eq hT_lip.continuous continuous_id

/-- Under $\limsup$-admissibility, the cluster fixed-point set equals the common fixed-point set
of all dynamic string-averaging operators. -/
theorem clusterFixedSet_eq_fixedSet_of_isLimsupAdmissible {H : Type*} [AddCommMonoid H]
    [Module ℝ H] {m : ℕ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω)) :
    clusterFixedSet U q Ω ω = fixedSet U q Ω ω := by
  ext x
  rw [mem_clusterFixedSet_iff, mem_fixedSet_iff]
  constructor
  · intro hx k
    exact hx (gdsaOp U q Ω ω k) (hadm.1 k)
  · intro hx T hT
    obtain ⟨k, -, rfl⟩ := mem_clusterOps_iff.mp hT 0
    exact hx k

/-- A finite collection $\Omega$ of strings of length $len$ is *fit* if every base index
$i \in \mathrm{Fin}(m)$ appears in the image of at least one string $t \in \Omega$. -/
def IsFit (m : ℕ) {len : ℕ} (Ω : Finset (Fin len → Fin m)) : Prop :=
  ∀ i : Fin m, ∃ t ∈ Ω, ∃ j : Fin len, t j = i

/-- Definitional equality for `IsFit`. -/
theorem isFit_def (m : ℕ) {len : ℕ} (Ω : Finset (Fin len → Fin m)) :
    IsFit m Ω = ∀ i : Fin m, ∃ t ∈ Ω, ∃ j : Fin len, t j = i :=
  rfl

/-- Characterization of `IsFit`. -/
@[simp, grind =]
theorem isFit_iff {m len : ℕ} {Ω : Finset (Fin len → Fin m)} :
    IsFit m Ω ↔ ∀ i : Fin m, ∃ t ∈ Ω, ∃ j : Fin len, t j = i :=
  Iff.rfl

/-- A sequence $x : \mathbb{N} \to H$ is generated by the General Dynamic String-Averaging (GDSA)
algorithm with relaxation parameters $\lambda : \mathbb{N} \to \mathbb{R}$ if
$x_{k+1} = x_k + \lambda_k (T_{(\Omega_k, \omega_k)}(x_k) - x_k)$ for all $k$. -/
def IsGDSASeq {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (x : ℕ → H) : Prop :=
  IsAlg1Seq (gdsaOp U q Ω ω) lam x

/-- Definitional equality for `IsGDSASeq`. -/
theorem isGDSASeq_def {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (x : ℕ → H) :
    IsGDSASeq U q Ω ω lam x = IsAlg1Seq (gdsaOp U q Ω ω) lam x :=
  rfl

/-- Characterization of `IsGDSASeq`. -/
@[simp, grind =]
theorem isGDSASeq_iff {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ} {U : Fin m → H → H}
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {lam : ℕ → ℝ} {x : ℕ → H} :
    IsGDSASeq U q Ω ω lam x ↔ IsAlg1Seq (gdsaOp U q Ω ω) lam x :=
  Iff.rfl

/-- Given any initial point $x_0 \in H$ and relaxation schedule $\lambda$, there exists a sequence
generated by the GDSA algorithm starting at $x_0$. -/
theorem exists_isGDSASeq {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ} (U : Fin m → H → H)
    (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (x₀ : H) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ IsGDSASeq U q Ω ω lam x := by
  let x : ℕ → H := Nat.rec x₀ fun k xk ↦ xk + lam k • (gdsaOp U q Ω ω k xk - xk)
  exact ⟨x, rfl, fun _ ↦ rfl⟩

end GDSADefinitions

/-! ### Strong Coherence and Output-Operator Relaxation -/

section StrongCoherenceAndRelaxation

/-- Under $\limsup$-admissibility of `gdsaOp U q Ω ω`, the cluster fixed-point set coincides
with the common fixed-point set and the operator sequence `gdsaOp U q Ω ω` is strongly
coherent. -/
theorem isStronglyCoherent_gdsaOp_of_isLimsupAdmissible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} {U : Fin m → H → H} {α : Fin m → ℝ}
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω)) :
    clusterFixedSet U q Ω ω = fixedSet U q Ω ω ∧ IsStronglyCoherent (gdsaOp U q Ω ω) := by
  have heq : clusterFixedSet U q Ω ω = fixedSet U q Ω ω :=
    clusterFixedSet_eq_fixedSet_of_isLimsupAdmissible hadm
  refine ⟨heq, ?_⟩
  have hU_lip : ∀ i, LipschitzWith 1 (U i) := fun i ↦ (hU i).lipschitzWith_one
  let C : clusterOps U q Ω ω → Set H := fun T ↦ Function.fixedPoints T.1
  let Iseq : ℕ → Set (clusterOps U q Ω ω) := fun k ↦ {T | T.1 = gdsaOp U q Ω ω k}
  have hCF : (⋂ T : clusterOps U q Ω ω, C T) ⊆
      ⋂ k : ℕ, Function.fixedPoints (gdsaOp U q Ω ω k) := by
    have hi : (⋂ T : clusterOps U q Ω ω, C T) = clusterFixedSet U q Ω ω := by
      ext x
      simp only [C, Set.mem_iInter, Subtype.forall, mem_clusterFixedSet_iff,
        Function.mem_fixedPoints_iff]
    rw [hi, heq, fixedSet_def]
  have hadm_ctrl : ∀ T : clusterOps U q Ω ω,
      ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), T ∈ Iseq n := by
    intro T
    obtain ⟨M, hM, hcov⟩ := hadm.2 T.1 T.2
    refine ⟨M, hM, fun k ↦ ?_⟩
    obtain ⟨n, hn, hn_eq⟩ := hcov k
    exact ⟨n, hn, hn_eq.symm⟩
  have hlim : ∀ (T : clusterOps U q Ω ω) (w : H) (x : ℕ → H) (φ : ℕ → ℕ),
      IsBounded (Set.range x) → StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      (∀ k, T ∈ Iseq (φ k)) →
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) →
      Tendsto (fun k ↦ gdsaOp U q Ω ω k (x k) - x k) atTop (𝓝 0) →
      w ∈ C T := by
    intro T w x φ _ hφ hw hactive _ hres
    obtain ⟨k₀, -, hk₀⟩ := mem_clusterOps_iff.mp T.2 0
    have hT_lip : LipschitzWith 1 T.1 := by
      rw [← hk₀]
      exact lipschitzWith_one_gdsaOp hU_lip k₀ (hω_nonneg k₀) (hω_sum k₀)
    have hres_sub : Tendsto (fun k ↦ x (φ k) - T.1 (x (φ k))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun k ↦ -(gdsaOp U q Ω ω (φ k) (x (φ k)) - x (φ k)))
          atTop (𝓝 0) := by
        simpa only [neg_zero, Function.comp_def] using (hres.comp hφ.tendsto_atTop).neg
      refine hneg.congr fun k ↦ ?_
      have hact : T.1 = gdsaOp U q Ω ω (φ k) := hactive k
      rw [hact]
      abel
    exact hT_lip.isWeaklyDemiclosedAtZero (fun k ↦ x (φ k)) w hw hres_sub
  exact isStronglyCoherent_of_admissible_control hCF hadm_ctrl hlim

/-- Every dynamic string-averaging operator `gdsaOp U q Ω ω k` is
`rhoFamily (maxStringLen q) hm α`-firmly nonexpansive. -/
private lemma isRhoFirmlyNonexpansive_gdsaOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (k : ℕ) :
    IsRhoFirmlyNonexpansive (rhoFamily (maxStringLen q) hm α) (gdsaOp U q Ω ω k) := by
  let ρ : ℝ := rhoFamily (maxStringLen q) hm α
  have hρ_nn : 0 ≤ ρ := rhoFamily_nonneg (maxStringLen q) hm hα
  have hUi : ∀ i : Fin m, IsRhoFirmlyNonexpansive ((2 - α i) / α i) (U i) := by
    intro i
    obtain ⟨_, V, hV, hUV⟩ := isRelaxedFirmlyNonexpansive_iff.mp (hU i)
    rw [hUV]
    exact (isFirmlyNonexpansive_iff_isRhoFirmlyNonexpansive_krasnoselskiiAvg (hα i) V).mp hV
  let rStr : (Fin (q k) → Fin m) → ℝ := fun t ↦
    (Finset.univ.inf' ⟨⟨0, hq_pos k⟩, Finset.mem_univ _⟩ (fun j ↦ (2 - α (t j)) / α (t j))) /
      (q k : ℝ)
  have hρ_le_rStr : ∀ t ∈ Ω k, ρ ≤ rStr t := fun t _ ↦ by
    have hM_ge : (q k : ℝ) ≤ (maxStringLen q : ℝ) := by exact_mod_cast le_maxStringLen hq_bdd k
    have hqk_pos : (0 : ℝ) < (q k : ℝ) := by exact_mod_cast hq_pos k
    let mFam : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (2 - α i) / α i)
    have hmFam_nn : 0 ≤ mFam :=
      Finset.le_inf' _ _ fun i _ ↦ div_nonneg (sub_nonneg.mpr (hα i).2) (hα i).1.le
    have hmFam_le : mFam ≤
        Finset.univ.inf' ⟨⟨0, hq_pos k⟩, Finset.mem_univ _⟩ (fun j ↦ (2 - α (t j)) / α (t j)) :=
      Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le (fun i ↦ (2 - α i) / α i) (Finset.mem_univ (t j))
    calc ρ ≤ (maxStringLen q : ℝ)⁻¹ * mFam := min_le_left _ _
      _ ≤ (q k : ℝ)⁻¹ * mFam := mul_le_mul_of_nonneg_right (inv_anti₀ hqk_pos hM_ge) hmFam_nn
      _ ≤ (q k : ℝ)⁻¹ * Finset.univ.inf' ⟨⟨0, hq_pos k⟩, Finset.mem_univ _⟩
          (fun j ↦ (2 - α (t j)) / α (t j)) :=
          mul_le_mul_of_nonneg_left hmFam_le (inv_nonneg.mpr hqk_pos.le)
      _ = rStr t := by rw [inv_mul_eq_div]
  let rMin : ℝ := (Ω k).inf' (hΩ_ne k) rStr
  have hrMin_nn : 0 ≤ rMin := hρ_nn.trans (Finset.le_inf' (hΩ_ne k) rStr hρ_le_rStr)
  have hrMin_FNE : ∀ t ∈ Ω k, IsRhoFirmlyNonexpansive rMin (stringOp U t) := fun t ht ↦
    (isRhoFirmlyNonexpansive_compFin (hq_pos k) fun j ↦ hUi (t j)).mono
      hrMin_nn (Finset.inf'_le rStr ht)
  exact (isRhoFirmlyNonexpansive_sum_smul_finset (hω_nonneg k) (hω_sum k) hrMin_nn
    hrMin_FNE).mono hρ_nn (Finset.le_inf' (hΩ_ne k) rStr hρ_le_rStr)

/-- Representation of the relaxed GDSA operators `krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)`
as relaxations of firmly nonexpansive operators `S k` with relaxation parameters in
`[2 * ε / (1 + ρ), 2 - 2 * ε / (1 + ρ)]`. -/
theorem exists_firmlyNonexpansive_gdsaOp_relax {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε)) :
    ∃ S : ℕ → H → H,
      2 * ε / (1 + rhoFamily (maxStringLen q) hm α) ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ k, IsFirmlyNonexpansive (S k)) ∧
      (∀ k, krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) =
        krasnoselskiiAvg (2 * lam k / (1 + rhoFamily (maxStringLen q) hm α)) (S k)) ∧
      (∀ k, 2 * lam k / (1 + rhoFamily (maxStringLen q) hm α) ∈
        Set.Icc (2 * ε / (1 + rhoFamily (maxStringLen q) hm α))
          (2 - 2 * ε / (1 + rhoFamily (maxStringLen q) hm α))) := by
  let ρ : ℝ := rhoFamily (maxStringLen q) hm α
  have hρ_nn : 0 ≤ ρ := rhoFamily_nonneg (maxStringLen q) hm hα
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hδ : 2 * ε / (1 + ρ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) h1ρ_pos, (div_le_one h1ρ_pos).mpr (by linarith [(hlam 0).1, (hlam 0).2])⟩
  refine ⟨fun k ↦ krasnoselskiiAvg ((1 + ρ) / 2) (gdsaOp U q Ω ω k), hδ, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · exact (isRhoFirmlyNonexpansive_iff_isFirmlyNonexpansive_krasnoselskiiAvg hρ_nn
      (gdsaOp U q Ω ω k)).mp
      (isRhoFirmlyNonexpansive_gdsaOp hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum k)
  · rw [krasnoselskiiAvg_krasnoselskiiAvg, show 2 * lam k / (1 + ρ) * ((1 + ρ) / 2) = lam k by
      field_simp [h1ρ_pos.ne']]
  · refine ⟨div_le_div_of_nonneg_right (by linarith [(hlam k).1]) h1ρ_pos.le, ?_⟩
    have h2 : 2 * lam k / (1 + ρ) ≤ (2 * (1 + ρ) - 2 * ε) / (1 + ρ) :=
      div_le_div_of_nonneg_right (by linarith [(hlam k).2]) h1ρ_pos.le
    have heq : (2 * (1 + ρ) - 2 * ε) / (1 + ρ) = 2 - 2 * ε / (1 + ρ) := by
      field_simp [h1ρ_pos.ne']
    linarith

/-- For $\lambda_k \in [\varepsilon, 1 + \rho - \varepsilon]$ ($\varepsilon > 0$), the relaxed
GDSA operator `(gdsaOp U q Ω ω k)_{lam k}` is $((1 + \rho - \lambda_k) \lambda_k^{-1})$-firmly
nonexpansive and $1$-Lipschitz. -/
theorem isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε)) :
    ∀ k,
      IsRhoFirmlyNonexpansive ((1 + rhoFamily (maxStringLen q) hm α - lam k) / lam k)
        (krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) ∧
      LipschitzWith 1 (krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) := by
  let ρ : ℝ := rhoFamily (maxStringLen q) hm α
  have h1ρ_pos : 0 < 1 + ρ := by linarith [rhoFamily_nonneg (maxStringLen q) hm hα]
  obtain ⟨S, hδ, hS_fne, hS_eq, hS_mem⟩ :=
    exists_firmlyNonexpansive_gdsaOp_relax hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hε hlam
  intro k
  let tk : ℝ := 2 * lam k / (1 + ρ)
  have htk_Ioc : tk ∈ Set.Ioc (0 : ℝ) 2 :=
    ⟨lt_of_lt_of_le hδ.1 (hS_mem k).1, (hS_mem k).2.trans (by linarith [hδ.1])⟩
  have hcoeff : (2 - tk) / tk = (1 + ρ - lam k) / lam k := by
    have hlam_pos : 0 < lam k := lt_of_lt_of_le hε (hlam k).1
    dsimp only [tk]; field_simp [h1ρ_pos.ne', hlam_pos.ne']
  have hRFNE : IsRelaxedFirmlyNonexpansive tk (krasnoselskiiAvg tk (S k)) :=
    ⟨⟨htk_Ioc.1.le, htk_Ioc.2⟩, S k, hS_fne k, rfl⟩
  rw [hS_eq k]
  refine ⟨?_, hRFNE.lipschitzWith_one⟩
  rw [← hcoeff]
  exact (isFirmlyNonexpansive_iff_isRhoFirmlyNonexpansive_krasnoselskiiAvg htk_Ioc (S k)).mp
    (hS_fne k)

end StrongCoherenceAndRelaxation

/-! ### Main Convergence and Bounded Perturbations Resilience Theorems -/

section MainGDSAConvergence

/-- Weak convergence of the GDSA algorithm to a point in `clusterFixedSet U q Ω ω` in a complete
real inner product space under $\limsup$-admissibility. -/
theorem gdsa_weak_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {x : ℕ → H} (hx : IsGDSASeq U q Ω ω lam x) :
    ∃ z ∈ clusterFixedSet U q Ω ω,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  let ρ : ℝ := rhoFamily (maxStringLen q) hm α
  have hρ_nn : 0 ≤ ρ := rhoFamily_nonneg (maxStringLen q) hm hα
  have hρ_le : ρ ≤ 1 := rhoFamily_le_one (maxStringLen q) hm α
  have ⟨heq_fix, hst⟩ :=
    isStronglyCoherent_gdsaOp_of_isLimsupAdmissible hU hω_nonneg hω_sum hadm
  obtain ⟨S, hδ, hS_fne, hS_eq, hS_mem⟩ :=
    exists_firmlyNonexpansive_gdsaOp_relax hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hε hlam
  let t : ℕ → ℝ := fun k ↦ 2 * lam k / (1 + ρ)
  have hS_cut : ∀ k, IsCutter (S k) := fun k ↦ IsFirmlyNonexpansive.isCutter (hS_fne k)
  have hS_alg : IsAlg1Seq S t x := fun k ↦ by
    have hx_eq : x (k + 1) = krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (x k) :=
      isAlg1Seq_eq_krasnoselskiiAvg hx k
    rw [hx_eq, hS_eq k, krasnoselskiiAvg_apply]
    module
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hS_coh : IsCoherent S := by
    have hS_def : S = fun k ↦ krasnoselskiiAvg ((1 + ρ) / 2) (gdsaOp U q Ω ω k) := by
      funext k; ext y
      have hlam_k : 0 < lam k := lt_of_lt_of_le hε (hlam k).1
      have ht_ne : t k ≠ 0 := (lt_of_lt_of_le hδ.1 (hS_mem k).1).ne'
      have hxy := congrFun (hS_eq k) y
      rw [krasnoselskiiAvg_apply, krasnoselskiiAvg_apply] at hxy
      have hlin : t k • (S k y - y) = lam k • (gdsaOp U q Ω ω k y - y) := by
        calc t k • (S k y - y) = ((1 - t k) • y + t k • S k y) - y := by module
          _ = ((1 - lam k) • y + lam k • gdsaOp U q Ω ω k y) - y := by rw [hxy]
          _ = lam k • (gdsaOp U q Ω ω k y - y) := by module
      have ht_inv : (t k)⁻¹ * lam k = (1 + ρ) / 2 := by
        dsimp only [t]; field_simp [h1ρ_pos.ne', hlam_k.ne']
      have hS_val : S k y - y = ((1 + ρ) / 2) • (gdsaOp U q Ω ω k y - y) := by
        calc S k y - y = (t k)⁻¹ • (t k • (S k y - y)) := by rw [inv_smul_smul₀ ht_ne]
          _ = (t k)⁻¹ • (lam k • (gdsaOp U q Ω ω k y - y)) := by rw [hlin]
          _ = ((1 + ρ) / 2) • (gdsaOp U q Ω ω k y - y) := by rw [smul_smul, ht_inv]
      rw [krasnoselskiiAvg_apply]
      calc S k y = y + (S k y - y) := by abel
        _ = (1 - (1 + ρ) / 2) • y + ((1 + ρ) / 2) • gdsaOp U q Ω ω k y := by
            rw [hS_val]; module
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
    have hcoeff_mem : ∀ _k : ℕ, (1 + ρ) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      fun _ ↦ ⟨by linarith, by linarith⟩
    rw [hS_def]
    exact ((isStronglyCoherent_krasnoselskiiAvg_iff hhalf_mem hcoeff_mem
      (gdsaOp U q Ω ω)).mpr hst).isCoherent
  have hS_fix : (⋂ k, Function.fixedPoints (S k)) = clusterFixedSet U q Ω ω := by
    rw [heq_fix, fixedSet_def]
    refine Set.iInter_congr fun k ↦ ?_
    have ht_ne : t k ≠ 0 := (lt_of_lt_of_le hδ.1 (hS_mem k).1).ne'
    have hlam_ne : lam k ≠ 0 := (lt_of_lt_of_le hε (hlam k).1).ne'
    rw [← fixedPoints_krasnoselskiiAvg ht_ne (S k), ← hS_eq k,
      fixedPoints_krasnoselskiiAvg hlam_ne (gdsaOp U q Ω ω k)]
  have hne_S : (⋂ k, Function.fixedPoints (S k)).Nonempty := by rwa [hS_fix]
  obtain ⟨z, hz_mem, hz_lim⟩ :=
    tendsto_toWeakSpace_alg1_of_isCoherent hS_cut hS_coh hne_S hδ hS_mem hS_alg
  exact ⟨z, hS_fix ▸ hz_mem, hz_lim⟩

private lemma gdsa_fejer_step_from {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {hm : 0 < m} {U : Fin m → H → H} {α : Fin m → ℝ} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {ε : ℝ} {lam : ℕ → ℝ} {x : ℕ → H} {C : Set H} {k₀ : ℕ}
    (hFNE : ∀ k, IsRhoFirmlyNonexpansive ((1 + rhoFamily (maxStringLen q) hm α - lam k) / lam k)
      (krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)))
    (hne : C.Nonempty) (hC_fix : ∀ z ∈ C, ∀ k ≥ k₀, gdsaOp U q Ω ω k z = z)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    (hx : IsGDSASeq U q Ω ω lam x) :
    Metric.IsFejerMonotone C (fun k ↦ x (k₀ + k)) ∧
      (∀ z ∈ C, ∀ k ≥ k₀,
        ‖x (k + 1) - z‖ ^ 2 ≤
          ‖x k - z‖ ^ 2 -
            ε / (1 + rhoFamily (maxStringLen q) hm α - ε) * ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  let ρ : ℝ := rhoFamily (maxStringLen q) hm α
  have hc_pos : 0 < ε / (1 + ρ - ε) :=
    div_pos hε (lt_of_lt_of_le hε ((hlam 0).1.trans (hlam 0).2))
  have hstep : ∀ z ∈ C, ∀ k ≥ k₀,
      ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 - ε / (1 + ρ - ε) * ‖x (k + 1) - x k‖ ^ 2 := by
    intro z hz k hk
    have hlam_pos : 0 < lam k := lt_of_lt_of_le hε (hlam k).1
    have hT_fix : krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) z = z := by
      rw [krasnoselskiiAvg_apply, hC_fix z hz k hk]; module
    have hineq := (hFNE k).2 (x k) z
    rw [← isAlg1Seq_eq_krasnoselskiiAvg hx k, hT_fix, sub_self, sub_zero,
      norm_sub_rev (x k) (x (k + 1))] at hineq
    have hcoeff_le : ε / (1 + ρ - ε) ≤ (1 + ρ - lam k) / lam k := by
      have hdenom : 0 < 1 + ρ - ε := lt_of_lt_of_le hε ((hlam k).1.trans (hlam k).2)
      rw [div_le_div_iff₀ hdenom hlam_pos]; nlinarith [(hlam k).2]
    have hmul : ε / (1 + ρ - ε) * ‖x (k + 1) - x k‖ ^ 2 ≤
        (1 + ρ - lam k) / lam k * ‖x (k + 1) - x k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
    linarith
  have hfejer : Metric.IsFejerMonotone C (fun k ↦ x (k₀ + k)) := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz k
    rw [dist_eq_norm, dist_eq_norm, show k₀ + (k + 1) = (k₀ + k) + 1 by omega]
    have hs := hstep z hz (k₀ + k) (Nat.le_add_right k₀ k)
    have hnn : 0 ≤ ε / (1 + ρ - ε) * ‖x (k₀ + k + 1) - x (k₀ + k)‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    have habs := sq_le_sq.mp (show ‖x (k₀ + k + 1) - z‖ ^ 2 ≤ ‖x (k₀ + k) - z‖ ^ 2 by linarith)
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have hlim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    obtain ⟨z₀, hz₀⟩ := hne
    have hqfejer := quasi_fejer_additive (u := fun k ↦ ‖x (k₀ + k) - z₀‖ ^ 2)
      (b := fun k ↦ ε / (1 + ρ - ε) * ‖x (k₀ + k + 1) - x (k₀ + k)‖ ^ 2) (ε := fun _ ↦ 0)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _)) (fun _ ↦ le_rfl)
      (fun k ↦ by
        rw [add_zero, show k₀ + (k + 1) = k₀ + k + 1 by omega]
        exact hstep z₀ hz₀ (k₀ + k) (Nat.le_add_right k₀ k)) summable_zero
    have hsq_lim : Tendsto (fun k ↦ ‖x (k₀ + k + 1) - x (k₀ + k)‖ ^ 2) atTop (𝓝 0) := by
      have hmul := hqfejer.2.1.const_mul (ε / (1 + ρ - ε))⁻¹
      rw [mul_zero] at hmul
      exact hmul.congr fun k ↦ by rw [inv_mul_cancel_left₀ hc_pos.ne']
    have hnorm_lim : Tendsto (fun k ↦ ‖x (k₀ + k + 1) - x (k₀ + k)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    exact (tendsto_add_atTop_iff_nat k₀).mp <|
      hnorm_lim.congr fun k ↦ by simp only [add_comm k₀ k]
  exact ⟨hfejer, hstep, hlim⟩

/-- Fejér monotonicity, quantitative squared-step descent, and asymptotic regularity
$\|x_{k+1} - x_k\| \to 0$ of the GDSA algorithm. -/
theorem gdsa_fejer_monotone_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {x : ℕ → H} (hx : IsGDSASeq U q Ω ω lam x) :
    Metric.IsFejerMonotone (clusterFixedSet U q Ω ω) x ∧
      (∀ z ∈ clusterFixedSet U q Ω ω, ∀ k : ℕ,
        ‖x (k + 1) - z‖ ^ 2 ≤
          ‖x k - z‖ ^ 2 -
            ε / (1 + rhoFamily (maxStringLen q) hm α - ε) * ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hFNE := fun k ↦ (isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp
    hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hε hlam k).1
  have heq_fix := clusterFixedSet_eq_fixedSet_of_isLimsupAdmissible hadm
  obtain ⟨hfejer, hstep, hlim⟩ := gdsa_fejer_step_from hFNE hne (k₀ := 0) (fun z hz k _ ↦ by
    rw [heq_fix, mem_fixedSet_iff] at hz; exact hz k) hε hlam hx
  exact ⟨by simpa only [zero_add] using hfejer, fun z hz k ↦ hstep z hz k (Nat.zero_le k), hlim⟩

private lemma eq_sum_Ico_succ_sub {H : Type*} [AddCommGroup H] (x : ℕ → H) :
    ∀ {a b : ℕ}, a ≤ b → x b - x a = ∑ i ∈ Finset.Ico a b, (x (i + 1) - x i)
  | a, b, hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d),
        ← ih (Nat.le_add_right a d)]
      abel

/-- Strong convergence of the GDSA algorithm in a complete real inner product space when every
cluster operator is approximately shrinking and the cluster fixed-point family is boundedly
regular. -/
theorem gdsa_strong_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    (hshrink : ∀ T : clusterOps U q Ω ω, IsApproximatelyShrinking T.1)
    (hbreg : IsBoundedlyRegular (fun T : clusterOps U q Ω ω ↦ Function.fixedPoints T.1))
    {x : ℕ → H} (hx : IsGDSASeq U q Ω ω lam x) :
    ∃ z ∈ clusterFixedSet U q Ω ω, Tendsto x atTop (𝓝 z) := by
  classical
  obtain ⟨hfejer, -, hstep_lim⟩ := gdsa_fejer_monotone_step
    hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam hx
  have hbdd_x : Bornology.IsBounded (Set.range x) := hfejer.isBounded_range hne
  have hU_lip : ∀ i, LipschitzWith 1 (U i) := fun i ↦ (hU i).lipschitzWith_one
  have hclosed : IsClosed (clusterFixedSet U q Ω ω) :=
    isClosed_clusterFixedSet_of_lipschitzWith_one hU_lip hω_nonneg hω_sum
  have hdist_T : ∀ T : clusterOps U q Ω ω,
      Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T.1)) atTop (𝓝 0) := by
    intro T
    obtain ⟨M, hM_pos, hcov⟩ := hadm.2 T.1 T.2
    choose n hn_mem hn_eq using fun k ↦ hcov k
    have hn_atTop : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hn_mem k).1) tendsto_id
    have hstep_n : Tendsto (fun k ↦ ‖x (n k + 1) - x (n k)‖) atTop (𝓝 0) :=
      hstep_lim.comp hn_atTop
    have hres_n : Tendsto (fun k ↦ ‖T.1 (x (n k)) - x (n k)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using hstep_n.const_mul ε⁻¹)
      have hlam_k : ε ≤ lam (n k) := (hlam (n k)).1
      have hdiff : x (n k + 1) - x (n k) = lam (n k) • (T.1 (x (n k)) - x (n k)) := by
        rw [hx (n k), hn_eq k]; abel
      have hmul : ε * ‖T.1 (x (n k)) - x (n k)‖ ≤ ‖x (n k + 1) - x (n k)‖ := by
        rw [hdiff, norm_smul_of_nonneg (hε.le.trans hlam_k)]
        exact mul_le_mul_of_nonneg_right hlam_k (norm_nonneg _)
      have hmul' := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε.le)
      rwa [inv_mul_cancel_left₀ hε.ne'] at hmul'
    have hinf_n : Tendsto (fun k ↦ Metric.infDist (x (n k)) (Function.fixedPoints T.1))
        atTop (𝓝 0) :=
      (hshrink T).tendsto_infDist_fixedPoints
        (hbdd_x.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (n k))) hres_n
    have hdiff_n : Tendsto (fun k ↦ ‖x k - x (n k)‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      let δ' : ℝ := δ / ((M : ℝ) + 1)
      have hδ'_pos : 0 < δ' := by positivity
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hstep_lim δ' hδ'_pos
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
      have hterm_le : ∀ i ∈ Finset.Ico k (n k), ‖x (i + 1) - x i‖ ≤ δ' := fun i hi ↦ by
        have hdist := hK i (hk.trans (Finset.mem_Ico.mp hi).1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist; exact hdist.le
      have hcard_le : ((n k - k : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by have := (hn_mem k).2; omega : n k - k ≤ M)
      have hMδ : (M : ℝ) * δ' < δ := by
        dsimp only [δ']; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      calc ‖x (n k) - x k‖
          ≤ ∑ i ∈ Finset.Ico k (n k), ‖x (i + 1) - x i‖ := by
            rw [eq_sum_Ico_succ_sub x (hn_mem k).1]; exact norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.Ico k (n k), δ' := Finset.sum_le_sum hterm_le
        _ = ((n k - k : ℕ) : ℝ) * δ' := by simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (M : ℝ) * δ' := mul_le_mul_of_nonneg_right hcard_le hδ'_pos.le
        _ < δ := hMδ
    have hadd_lim : Tendsto (fun k ↦ ‖x k - x (n k)‖ +
        Metric.infDist (x (n k)) (Function.fixedPoints T.1)) atTop (𝓝 0) := by
      simpa only [add_zero] using hdiff_n.add hinf_n
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hadd_lim
    have hT_ne : (Function.fixedPoints T.1).Nonempty :=
      let ⟨z₀, hz₀⟩ := hne; ⟨z₀, mem_clusterFixedSet_iff.mp hz₀ T.1 T.2⟩
    have hinf_le : Metric.infDist (x k) (Function.fixedPoints T.1) ≤
        dist (x k) (x (n k)) + Metric.infDist (x (n k)) (Function.fixedPoints T.1) :=
      le_of_forall_pos_lt_add fun δ hδ ↦ by
        obtain ⟨z, hz, hyz⟩ := (Metric.infDist_lt_iff hT_ne).mp
          (lt_add_of_pos_right (Metric.infDist (x (n k)) (Function.fixedPoints T.1)) hδ)
        exact (Metric.infDist_le_dist_of_mem (x := x k) hz).trans_lt
          (by linarith [dist_triangle (x k) (x (n k)) z])
    simpa only [dist_eq_norm] using hinf_le
  have hinter_eq : (⋂ T : clusterOps U q Ω ω, Function.fixedPoints T.1) =
      clusterFixedSet U q Ω ω := by
    ext y; simp only [Set.mem_iInter, Subtype.forall, mem_clusterFixedSet_iff,
      Function.mem_fixedPoints_iff]
  have hinf_inter : Tendsto (fun k ↦ Metric.infDist (x k) (clusterFixedSet U q Ω ω))
      atTop (𝓝 0) := by rw [← hinter_eq]; exact hbreg.tendsto_infDist_iInter hbdd_x hdist_T
  exact (hfejer.exists_mem_and_tendsto_iff_tendsto_infDist_zero hne hclosed).mpr hinf_inter

private lemma gdsaOp_shift_eq {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (k₀ : ℕ) :
    gdsaOp U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k)) (fun k ↦ ω (k₀ + k)) =
      fun k ↦ gdsaOp U q Ω ω (k₀ + k) :=
  rfl

private lemma isGDSASeq_shift {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    {U : Fin m → H → H} {q : ℕ → ℕ} {Ω : ∀ k, Finset (Fin (q k) → Fin m)}
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ} {lam : ℕ → ℝ} {x : ℕ → H}
    (hx : IsGDSASeq U q Ω ω lam x) (k₀ : ℕ) :
    IsGDSASeq U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k)) (fun k ↦ ω (k₀ + k))
      (fun k ↦ lam (k₀ + k)) (fun k ↦ x (k₀ + k)) := fun k ↦ by
  change x (k₀ + (k + 1)) = x (k₀ + k) + lam (k₀ + k) •
    (gdsaOp U q Ω ω (k₀ + k) (x (k₀ + k)) - x (k₀ + k))
  rw [show k₀ + (k + 1) = (k₀ + k) + 1 by omega]
  exact hx (k₀ + k)

private lemma isBoundedlyRegular_clusterOps_shift {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {m : ℕ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hbreg : IsBoundedlyRegular (fun T : clusterOps U q Ω ω ↦ Function.fixedPoints T.1))
    (k₀ : ℕ) :
    IsBoundedlyRegular
      (fun T : clusterOps U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k)) (fun k ↦ ω (k₀ + k)) ↦
        Function.fixedPoints T.1) := by
  have hshift := clusterOps_shift U q Ω ω k₀
  have hinter_eq : (⋂ S : clusterOps U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k))
        (fun k ↦ ω (k₀ + k)), Function.fixedPoints S.1) =
      ⋂ S : clusterOps U q Ω ω, Function.fixedPoints S.1 := by
    ext w
    simp only [Set.mem_iInter, Subtype.forall]
    rw [hshift]
  refine ⟨hbreg.1.elim fun S ↦ ⟨⟨S.1, hshift.symm ▸ S.2⟩⟩, hinter_eq ▸ hbreg.2.1,
    fun z hz_bdd hz_dist ↦ ?_⟩
  have hdist_orig : ∀ S : clusterOps U q Ω ω,
      Tendsto (fun k ↦ Metric.infDist (z k) (Function.fixedPoints S.1)) atTop (𝓝 0) :=
    fun S ↦ hz_dist ⟨S.1, hshift.symm ▸ S.2⟩
  rw [hinter_eq]
  exact hbreg.tendsto_infDist_iInter hz_bdd hdist_orig

private lemma rhoFamily_maxStringLen_shift_le {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k)
    (hq_bdd : BddAbove (Set.range q)) {m : ℕ} (hm : 0 < m) {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2) (k₀ : ℕ) :
    rhoFamily (maxStringLen q) hm α ≤
      rhoFamily (maxStringLen (fun k ↦ q (k₀ + k))) hm α := by
  let q' : ℕ → ℕ := fun k ↦ q (k₀ + k)
  have hq'_bdd : BddAbove (Set.range q') :=
    hq_bdd.mono (Set.range_comp_subset_range (fun k ↦ k₀ + k) q)
  have hq'_pos : ∀ k, 1 ≤ q' k := fun k ↦ hq_pos (k₀ + k)
  have hM'_pos : (0 : ℝ) < (maxStringLen q' : ℝ) := by
    exact_mod_cast one_le_maxStringLen hq'_pos hq'_bdd
  have hM_le : (maxStringLen q' : ℝ) ≤ (maxStringLen q : ℝ) := by
    exact_mod_cast csSup_le (Set.range_nonempty q') (by
      rintro _ ⟨k, rfl⟩
      exact le_maxStringLen hq_bdd (k₀ + k))
  have hinv_le : (maxStringLen q : ℝ)⁻¹ ≤ (maxStringLen q' : ℝ)⁻¹ :=
    inv_anti₀ hM'_pos hM_le
  let mFam : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (2 - α i) / α i)
  have hmFam_nn : 0 ≤ mFam :=
    Finset.le_inf' _ _ fun i _ ↦ div_nonneg (sub_nonneg.mpr (hα i).2) (hα i).1.le
  rw [rhoFamily_def, rhoFamily_def]
  exact min_le_min (mul_le_mul_of_nonneg_right hinv_le hmFam_nn) le_rfl

private lemma tailCompose_gdsa_eq_succ {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (U : Fin m → H → H) (q : ℕ → ℕ) (Ω : ∀ k, Finset (Fin (q k) → Fin m))
    (ω : ∀ k, (Fin (q k) → Fin m) → ℝ) (lam : ℕ → ℝ) (u : H) (q₀ k : ℕ) :
    tailCompose (fun n ↦ krasnoselskiiAvg (lam n) (gdsaOp U q Ω ω n)) q₀ k u =
      (Nat.rec u (fun j xj ↦ xj + lam (q₀ + j) •
        (gdsaOp U q Ω ω (q₀ + j) xj - xj)) : ℕ → H) (k + 1) := by
  induction k with
  | zero =>
    rw [tailCompose_zero]
    change krasnoselskiiAvg (lam q₀) (gdsaOp U q Ω ω q₀) u =
      u + lam (q₀ + 0) • (gdsaOp U q Ω ω (q₀ + 0) u - u)
    rw [krasnoselskiiAvg_apply, add_zero]
    module
  | succ k ih =>
    rw [tailCompose_succ, ih]
    change krasnoselskiiAvg (lam (q₀ + k + 1)) (gdsaOp U q Ω ω (q₀ + k + 1)) _ = _ +
      lam (q₀ + (k + 1)) • (gdsaOp U q Ω ω (q₀ + (k + 1)) _ - _)
    rw [krasnoselskiiAvg_apply, add_assoc]
    module

private lemma summable_bpr_err {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℕ → H → H} (hT_lip : ∀ k, LipschitzWith 1 (T k)) {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k)
    (hβ_sum : Summable β) {v y : ℕ → H} (hv_bdd : Bornology.IsBounded (Set.range v))
    (hy_step : ∀ k, y (k + 1) = T k (y k + β k • v k)) :
    Summable (fun k ↦ β k * ‖v k‖) ∧ ∀ k, ‖y (k + 1) - T k (y k)‖ ≤ β k * ‖v k‖ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hv_bdd
  refine ⟨?_, fun k ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hβ_pos k).le (norm_nonneg _))
      (fun k ↦ ?_) (hβ_sum.mul_left (max 0 M))
    have hvk : ‖v k‖ ≤ max 0 M := (hM (v k) (Set.mem_range_self k)).trans (le_max_right 0 M)
    rw [mul_comm (max 0 M)]
    exact mul_le_mul_of_nonneg_left hvk (hβ_pos k).le
  · rw [hy_step k, ← dist_eq_norm]
    have hdist := (hT_lip k).dist_le_mul (y k + β k • v k) (y k)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hβ_pos k).le] using hdist

/-- Weak bounded perturbations resilience of the relaxed GDSA operators with respect to
`clusterFixedSet U q Ω ω`. -/
theorem gdsa_weak_bpr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε)) :
    IsWeaklyBoundedPerturbationsResilient (clusterFixedSet U q Ω ω)
      (fun k ↦ krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) := by
  intro _ y₀ β v y ⟨hβ_pos, hβ_sum⟩ hv_bdd ⟨hy₀, hy_step⟩
  let T : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)
  have hC_closed : IsClosed (clusterFixedSet U q Ω ω) :=
    isClosed_clusterFixedSet_of_lipschitzWith_one
      (fun i ↦ (hU i).lipschitzWith_one) hω_nonneg hω_sum
  have hT_lip : ∀ k, LipschitzWith 1 (T k) := fun k ↦
    (isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp
      hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hε hlam k).2
  have htail : ∀ (u : H) (q₀ : ℕ), ∃ z ∈ clusterFixedSet U q Ω ω,
      Tendsto (fun k ↦ toWeakSpace ℝ H (tailCompose T q₀ k u)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    intro u q₀
    let q' : ℕ → ℕ := fun k ↦ q (q₀ + k)
    let Ω' : ∀ k, Finset (Fin (q' k) → Fin m) := fun k ↦ Ω (q₀ + k)
    let ω' : ∀ k, (Fin (q' k) → Fin m) → ℝ := fun k ↦ ω (q₀ + k)
    let lam' : ℕ → ℝ := fun k ↦ lam (q₀ + k)
    have hρ_le := rhoFamily_maxStringLen_shift_le hq_pos hq_bdd hm hα q₀
    let x' : ℕ → H := Nat.rec u fun k xk ↦ xk + lam (q₀ + k) • (gdsaOp U q Ω ω (q₀ + k) xk - xk)
    obtain ⟨z, hz_mem, hz_lim⟩ := gdsa_weak_conv hm hα hU (fun k ↦ hq_pos (q₀ + k))
      (hq_bdd.mono (Set.range_comp_subset_range (fun k ↦ q₀ + k) q))
      (fun k ↦ hΩ_ne (q₀ + k)) (fun k ↦ hω_nonneg (q₀ + k)) (fun k ↦ hω_sum (q₀ + k))
      ((clusterFixedSet_shift U q Ω ω q₀).symm ▸ hne)
      (by rw [gdsaOp_shift_eq]; exact isLimsupAdmissible_shift hadm q₀)
      hε (fun k ↦ ⟨(hlam (q₀ + k)).1, by linarith [(hlam (q₀ + k)).2]⟩)
      (fun _ ↦ rfl : IsGDSASeq U q' Ω' ω' lam' x')
    rw [clusterFixedSet_shift] at hz_mem
    refine ⟨z, hz_mem, (hz_lim.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_⟩
    rw [Function.comp_def, tailCompose_gdsa_eq_succ]
  obtain ⟨hγ_sum, hy_err⟩ := summable_bpr_err hT_lip hβ_pos hβ_sum hv_bdd hy_step
  exact tendsto_toWeakSpace_of_inexact_tail_nonexpansive hC_closed hT_lip htail
    (fun k ↦ mul_nonneg (hβ_pos k).le (norm_nonneg _)) hγ_sum hy_err

/-- Strong bounded perturbations resilience of the relaxed GDSA operators with respect to
`clusterFixedSet U q Ω ω` when every cluster operator is approximately shrinking and the cluster
fixed-point family is boundedly regular. -/
theorem gdsa_strong_bpr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    (hshrink : ∀ T : clusterOps U q Ω ω, IsApproximatelyShrinking T.1)
    (hbreg : IsBoundedlyRegular (fun T : clusterOps U q Ω ω ↦ Function.fixedPoints T.1)) :
    IsStronglyBoundedPerturbationsResilient (clusterFixedSet U q Ω ω)
      (fun k ↦ krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) := by
  intro _ y₀ β v y ⟨hβ_pos, hβ_sum⟩ hv_bdd ⟨hy₀, hy_step⟩
  let T : ℕ → H → H := fun k ↦ krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)
  have hC_closed : IsClosed (clusterFixedSet U q Ω ω) :=
    isClosed_clusterFixedSet_of_lipschitzWith_one
      (fun i ↦ (hU i).lipschitzWith_one) hω_nonneg hω_sum
  have hT_lip : ∀ k, LipschitzWith 1 (T k) := fun k ↦
    (isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp
      hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hε hlam k).2
  have htail : ∀ (u : H) (q₀ : ℕ), ∃ z ∈ clusterFixedSet U q Ω ω,
      Tendsto (fun k ↦ tailCompose T q₀ k u) atTop (𝓝 z) := by
    intro u q₀
    let q' : ℕ → ℕ := fun k ↦ q (q₀ + k)
    let Ω' : ∀ k, Finset (Fin (q' k) → Fin m) := fun k ↦ Ω (q₀ + k)
    let ω' : ∀ k, (Fin (q' k) → Fin m) → ℝ := fun k ↦ ω (q₀ + k)
    let lam' : ℕ → ℝ := fun k ↦ lam (q₀ + k)
    have hρ_le := rhoFamily_maxStringLen_shift_le hq_pos hq_bdd hm hα q₀
    let x' : ℕ → H := Nat.rec u fun k xk ↦ xk + lam (q₀ + k) • (gdsaOp U q Ω ω (q₀ + k) xk - xk)
    obtain ⟨z, hz_mem, hz_lim⟩ := gdsa_strong_conv hm hα hU (fun k ↦ hq_pos (q₀ + k))
      (hq_bdd.mono (Set.range_comp_subset_range (fun k ↦ q₀ + k) q))
      (fun k ↦ hΩ_ne (q₀ + k)) (fun k ↦ hω_nonneg (k := q₀ + k)) (fun k ↦ hω_sum (q₀ + k))
      ((clusterFixedSet_shift U q Ω ω q₀).symm ▸ hne)
      (by rw [gdsaOp_shift_eq]; exact isLimsupAdmissible_shift hadm q₀)
      hε (fun k ↦ ⟨(hlam (q₀ + k)).1, by linarith [(hlam (q₀ + k)).2]⟩)
      (fun S ↦ hshrink ⟨S.1, (clusterOps_shift U q Ω ω q₀) ▸ S.2⟩)
      (isBoundedlyRegular_clusterOps_shift hbreg q₀)
      (fun _ ↦ rfl : IsGDSASeq U q' Ω' ω' lam' x')
    rw [clusterFixedSet_shift] at hz_mem
    refine ⟨z, hz_mem, (hz_lim.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_⟩
    rw [Function.comp_def, tailCompose_gdsa_eq_succ]
  obtain ⟨hγ_sum, hy_err⟩ := summable_bpr_err hT_lip hβ_pos hβ_sum hv_bdd hy_step
  exact tendsto_of_inexact_tail_nonexpansive hC_closed hT_lip htail
    (fun k ↦ mul_nonneg (hβ_pos k).le (norm_nonneg _)) hγ_sum hy_err

end MainGDSAConvergence

/-! ### Tail-Shifted, Special-Parameter, and Finite-Dimensional Corollaries -/

section GDSACorollaries

/-- Weak convergence of the GDSA algorithm under tail $\limsup$-admissibility: if some tail
$k \mapsto T_{(\Omega_{k_0 + k}, \omega_{k_0 + k})}$ is $\limsup$-admissible, then any GDSA
sequence converges weakly to a point in `clusterFixedSet U q Ω ω`. -/
theorem gdsa_tail_shift_weak_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (htail : ∃ k₀ : ℕ, IsLimsupAdmissible (fun k ↦ gdsaOp U q Ω ω (k₀ + k)))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {x : ℕ → H} (hx : IsGDSASeq U q Ω ω lam x) :
    ∃ z ∈ clusterFixedSet U q Ω ω,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨k₀, hk₀⟩ := htail
  have hρ_le := rhoFamily_maxStringLen_shift_le hq_pos hq_bdd hm hα k₀
  obtain ⟨z, hz_mem, hz_lim⟩ := gdsa_weak_conv hm hα hU (fun k ↦ hq_pos (k₀ + k))
    (hq_bdd.mono (Set.range_comp_subset_range (fun k ↦ k₀ + k) q))
    (fun k ↦ hΩ_ne (k₀ + k)) (fun k ↦ hω_nonneg (k₀ + k)) (fun k ↦ hω_sum (k₀ + k))
    ((clusterFixedSet_shift U q Ω ω k₀).symm ▸ hne) hk₀ hε
    (fun k ↦ ⟨(hlam (k₀ + k)).1, by linarith [(hlam (k₀ + k)).2]⟩) (isGDSASeq_shift hx k₀)
  rw [clusterFixedSet_shift] at hz_mem
  refine ⟨z, hz_mem, (tendsto_add_atTop_iff_nat k₀).mp ?_⟩
  exact hz_lim.congr fun n ↦ by simp only [add_comm n k₀]

/-- Tail Fejér monotonicity, quantitative squared-step descent for $k \ge k_0$, and asymptotic
regularity $\|x_{k+1} - x_k\| \to 0$ starting from any threshold $k_0$ at which the shifted
operator sequence $k \mapsto T_{(\Omega_{k_0 + k}, \omega_{k_0 + k})}$ is $\limsup$-admissible. -/
theorem gdsa_tail_shift_fejer_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    {k₀ : ℕ} (htail : IsLimsupAdmissible (fun k ↦ gdsaOp U q Ω ω (k₀ + k)))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {x : ℕ → H} (hx : IsGDSASeq U q Ω ω lam x) :
    Metric.IsFejerMonotone (clusterFixedSet U q Ω ω) (fun k ↦ x (k₀ + k)) ∧
      (∀ z ∈ clusterFixedSet U q Ω ω, ∀ k ≥ k₀,
        ‖x (k + 1) - z‖ ^ 2 ≤
          ‖x k - z‖ ^ 2 -
            ε / (1 + rhoFamily (maxStringLen q) hm α - ε) * ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hFNE := fun k ↦ (isRhoFirmlyNonexpansive_krasnoselskiiAvg_gdsaOp
    hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hε hlam k).1
  have heq_fix : clusterFixedSet U q Ω ω =
      fixedSet U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k)) (fun k ↦ ω (k₀ + k)) := by
    rw [← clusterFixedSet_shift U q Ω ω k₀]
    exact clusterFixedSet_eq_fixedSet_of_isLimsupAdmissible htail
  refine gdsa_fejer_step_from hFNE hne (fun z hz k hk ↦ ?_) hε hlam hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [heq_fix, mem_fixedSet_iff] at hz
  exact hz d

/-- Strong convergence of the GDSA algorithm under tail $\limsup$-admissibility, approximate
shrinking of cluster operators, and bounded regularity of the cluster fixed-point family. -/
theorem gdsa_tail_shift_strong_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (htail : ∃ k₀ : ℕ, IsLimsupAdmissible (fun k ↦ gdsaOp U q Ω ω (k₀ + k)))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    (hshrink : ∀ T : clusterOps U q Ω ω, IsApproximatelyShrinking T.1)
    (hbreg : IsBoundedlyRegular (fun T : clusterOps U q Ω ω ↦ Function.fixedPoints T.1))
    {x : ℕ → H} (hx : IsGDSASeq U q Ω ω lam x) :
    ∃ z ∈ clusterFixedSet U q Ω ω, Tendsto x atTop (𝓝 z) := by
  obtain ⟨k₀, hk₀⟩ := htail
  have hρ_le := rhoFamily_maxStringLen_shift_le hq_pos hq_bdd hm hα k₀
  obtain ⟨z, hz_mem, hz_lim⟩ := gdsa_strong_conv hm hα hU (fun k ↦ hq_pos (k₀ + k))
    (hq_bdd.mono (Set.range_comp_subset_range (fun k ↦ k₀ + k) q))
    (fun k ↦ hΩ_ne (k₀ + k)) (fun k ↦ hω_nonneg (k₀ + k)) (fun k ↦ hω_sum (k₀ + k))
    ((clusterFixedSet_shift U q Ω ω k₀).symm ▸ hne) hk₀ hε
    (fun k ↦ ⟨(hlam (k₀ + k)).1, by linarith [(hlam (k₀ + k)).2]⟩)
    (fun S ↦ hshrink ⟨S.1, (clusterOps_shift U q Ω ω k₀) ▸ S.2⟩)
    (isBoundedlyRegular_clusterOps_shift hbreg k₀) (isGDSASeq_shift hx k₀)
  rw [clusterFixedSet_shift] at hz_mem
  refine ⟨z, hz_mem, (tendsto_add_atTop_iff_nat k₀).mp ?_⟩
  exact hz_lim.congr fun n ↦ by simp only [add_comm n k₀]

private lemma weaklyBPR_of_shift {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} {T : ℕ → H → H} (k₀ : ℕ)
    (hbpr : IsWeaklyBoundedPerturbationsResilient C (fun k ↦ T (k₀ + k)))
    (hexact : ∀ (x₀ : H) (x : ℕ → H),
      x 0 = x₀ ∧ (∀ k, x (k + 1) = T (k₀ + k) (x k)) →
      ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) :
    IsWeaklyBoundedPerturbationsResilient C T := by
  intro _ _ β v y ⟨hβ_pos, hβ_sum⟩ hv_bdd ⟨_, hy_step⟩
  obtain ⟨z, hz_mem, hz_lim⟩ := hbpr hexact (y k₀) (fun k ↦ β (k₀ + k))
    (fun k ↦ v (k₀ + k)) (fun k ↦ y (k₀ + k))
    ⟨fun k ↦ hβ_pos (k₀ + k), hβ_sum.comp_injective (add_right_injective k₀)⟩
    (hv_bdd.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k₀ + k)))
    ⟨rfl, fun k ↦ by rw [show k₀ + (k + 1) = (k₀ + k) + 1 by omega]; exact hy_step (k₀ + k)⟩
  exact ⟨z, hz_mem, (tendsto_add_atTop_iff_nat k₀).mp (hz_lim.congr fun n ↦ by
    simp only [add_comm n k₀])⟩

private lemma stronglyBPR_of_shift {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} {T : ℕ → H → H} (k₀ : ℕ)
    (hbpr : IsStronglyBoundedPerturbationsResilient C (fun k ↦ T (k₀ + k)))
    (hexact : ∀ (x₀ : H) (x : ℕ → H),
      x 0 = x₀ ∧ (∀ k, x (k + 1) = T (k₀ + k) (x k)) →
      ∃ z ∈ C, Tendsto x atTop (𝓝 z)) :
    IsStronglyBoundedPerturbationsResilient C T := by
  intro _ _ β v y ⟨hβ_pos, hβ_sum⟩ hv_bdd ⟨_, hy_step⟩
  obtain ⟨z, hz_mem, hz_lim⟩ := hbpr hexact (y k₀) (fun k ↦ β (k₀ + k))
    (fun k ↦ v (k₀ + k)) (fun k ↦ y (k₀ + k))
    ⟨fun k ↦ hβ_pos (k₀ + k), hβ_sum.comp_injective (add_right_injective k₀)⟩
    (hv_bdd.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k₀ + k)))
    ⟨rfl, fun k ↦ by rw [show k₀ + (k + 1) = (k₀ + k) + 1 by omega]; exact hy_step (k₀ + k)⟩
  exact ⟨z, hz_mem, (tendsto_add_atTop_iff_nat k₀).mp (hz_lim.congr fun n ↦ by
    simp only [add_comm n k₀])⟩

/-- Weak bounded perturbations resilience of the relaxed GDSA operators under tail
$\limsup$-admissibility. -/
theorem gdsa_tail_shift_weak_bpr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (htail : ∃ k₀ : ℕ, IsLimsupAdmissible (fun k ↦ gdsaOp U q Ω ω (k₀ + k)))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε)) :
    IsWeaklyBoundedPerturbationsResilient (clusterFixedSet U q Ω ω)
      (fun k ↦ krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) := by
  obtain ⟨k₀, hk₀⟩ := htail
  have hρ_le := rhoFamily_maxStringLen_shift_le hq_pos hq_bdd hm hα k₀
  have hlam' : ∀ k, lam (k₀ + k) ∈
      Set.Icc ε (1 + rhoFamily (maxStringLen (fun n ↦ q (k₀ + n))) hm α - ε) :=
    fun k ↦ ⟨(hlam (k₀ + k)).1, by linarith [(hlam (k₀ + k)).2]⟩
  have hne' : (clusterFixedSet U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k))
      (fun k ↦ ω (k₀ + k))).Nonempty := by rwa [clusterFixedSet_shift]
  have hq'_bdd : BddAbove (Set.range (fun k ↦ q (k₀ + k))) :=
    hq_bdd.mono (Set.range_comp_subset_range (fun k ↦ k₀ + k) q)
  have hbpr' := gdsa_weak_bpr hm hα hU (fun k ↦ hq_pos (k₀ + k)) hq'_bdd
    (fun k ↦ hΩ_ne (k₀ + k)) (fun k ↦ hω_nonneg (k₀ + k)) (fun k ↦ hω_sum (k₀ + k))
    hne' hk₀ hε hlam'
  rw [clusterFixedSet_shift] at hbpr'
  refine weaklyBPR_of_shift k₀ hbpr' fun _ x ⟨_, hx⟩ ↦ ?_
  have hweak := gdsa_weak_conv hm hα hU (fun k ↦ hq_pos (k₀ + k)) hq'_bdd
    (fun k ↦ hΩ_ne (k₀ + k)) (fun k ↦ hω_nonneg (k₀ + k)) (fun k ↦ hω_sum (k₀ + k))
    hne' hk₀ hε hlam' (x := x) fun k ↦ by
      change x (k + 1) = x k + lam (k₀ + k) • (gdsaOp U q Ω ω (k₀ + k) (x k) - x k)
      rw [hx k, krasnoselskiiAvg_apply]; module
  rwa [clusterFixedSet_shift] at hweak

/-- Strong bounded perturbations resilience of the relaxed GDSA operators under tail
$\limsup$-admissibility, approximate shrinking, and bounded regularity. -/
theorem gdsa_tail_shift_strong_bpr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (hm : 0 < m) {U : Fin m → H → H} {α : Fin m → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (htail : ∃ k₀ : ℕ, IsLimsupAdmissible (fun k ↦ gdsaOp U q Ω ω (k₀ + k)))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    (hshrink : ∀ T : clusterOps U q Ω ω, IsApproximatelyShrinking T.1)
    (hbreg : IsBoundedlyRegular (fun T : clusterOps U q Ω ω ↦ Function.fixedPoints T.1)) :
    IsStronglyBoundedPerturbationsResilient (clusterFixedSet U q Ω ω)
      (fun k ↦ krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) := by
  obtain ⟨k₀, hk₀⟩ := htail
  have hρ_le := rhoFamily_maxStringLen_shift_le hq_pos hq_bdd hm hα k₀
  have hlam' : ∀ k, lam (k₀ + k) ∈
      Set.Icc ε (1 + rhoFamily (maxStringLen (fun n ↦ q (k₀ + n))) hm α - ε) :=
    fun k ↦ ⟨(hlam (k₀ + k)).1, by linarith [(hlam (k₀ + k)).2]⟩
  have hne' : (clusterFixedSet U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k))
      (fun k ↦ ω (k₀ + k))).Nonempty := by rwa [clusterFixedSet_shift]
  have hq'_bdd : BddAbove (Set.range (fun k ↦ q (k₀ + k))) :=
    hq_bdd.mono (Set.range_comp_subset_range (fun k ↦ k₀ + k) q)
  have hshrink' : ∀ S : clusterOps U (fun k ↦ q (k₀ + k)) (fun k ↦ Ω (k₀ + k))
      (fun k ↦ ω (k₀ + k)), IsApproximatelyShrinking S.1 :=
    fun S ↦ hshrink ⟨S.1, (clusterOps_shift U q Ω ω k₀) ▸ S.2⟩
  have hbreg' := isBoundedlyRegular_clusterOps_shift hbreg k₀
  have hbpr' := gdsa_strong_bpr hm hα hU (fun k ↦ hq_pos (k₀ + k)) hq'_bdd
    (fun k ↦ hΩ_ne (k₀ + k)) (fun k ↦ hω_nonneg (k₀ + k)) (fun k ↦ hω_sum (k₀ + k))
    hne' hk₀ hε hlam' hshrink' hbreg'
  rw [clusterFixedSet_shift] at hbpr'
  refine stronglyBPR_of_shift k₀ hbpr' fun _ x ⟨_, hx⟩ ↦ ?_
  have hstr := gdsa_strong_conv hm hα hU (fun k ↦ hq_pos (k₀ + k)) hq'_bdd
    (fun k ↦ hΩ_ne (k₀ + k)) (fun k ↦ hω_nonneg (k₀ + k)) (fun k ↦ hω_sum (k₀ + k))
    hne' hk₀ hε hlam' hshrink' hbreg' (x := x) fun k ↦ by
      change x (k + 1) = x k + lam (k₀ + k) • (gdsaOp U q Ω ω (k₀ + k) (x k) - x k)
      rw [hx k, krasnoselskiiAvg_apply]; module
  rwa [clusterFixedSet_shift] at hstr

/-- When every relaxation parameter equals $2 (M + 1)^{-1}$ (with $M > 0$), `rhoFamily M hm α`
evaluates to $1$. -/
theorem gdsa_rhoFamily_eq_one {M m : ℕ} (hm : 0 < m) (hM : 0 < M) {α : Fin m → ℝ}
    (hα : ∀ i, α i = 2 / ((M : ℝ) + 1)) :
    rhoFamily M hm α = 1 := by
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hdiv : ∀ i : Fin m, (2 - α i) / α i = (M : ℝ) := fun i ↦ by
    rw [hα i]; have hden : (M : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [rhoFamily_def]
  have hinf : Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (2 - α i) / α i) =
      (M : ℝ) :=
    le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ ⟨0, hm⟩) (hdiv ⟨0, hm⟩).le)
      (Finset.le_inf' _ _ fun i _ ↦ (hdiv i).ge)
  rw [hinf, inv_mul_cancel₀ hM_ne, min_self]

/-- When every relaxation parameter equals $2$ (nonexpansive operators), `rhoFamily M hm α`
evaluates to $0$. -/
theorem gdsa_rhoFamily_eq_zero (M : ℕ) {m : ℕ} (hm : 0 < m) {α : Fin m → ℝ}
    (hα : ∀ i, α i = 2) :
    rhoFamily M hm α = 0 := by
  have hdiv : ∀ i : Fin m, (2 - α i) / α i = 0 := fun i ↦ by rw [hα i]; norm_num
  rw [rhoFamily_def]
  have hinf : Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (2 - α i) / α i) = 0 :=
    le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ ⟨0, hm⟩) (hdiv ⟨0, hm⟩).le)
      (Finset.le_inf' _ _ fun i _ ↦ (hdiv i).ge)
  rw [hinf, mul_zero]; norm_num

/-- In a finite-dimensional real inner product space, every GDSA sequence under
$\limsup$-admissibility converges strongly to a point in `clusterFixedSet U q Ω ω`. -/
theorem gdsa_finiteDimensional_strong_conv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ} (hm : 0 < m)
    {U : Fin m → H → H} {α : Fin m → ℝ} (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε))
    {x : ℕ → H} (hx : IsGDSASeq U q Ω ω lam x) :
    ∃ z ∈ clusterFixedSet U q Ω ω, Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz_mem, hz_weak⟩ :=
    gdsa_weak_conv hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam hx
  exact ⟨z, hz_mem, MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_weak⟩

/-- In a finite-dimensional real inner product space, the relaxed GDSA operators are strongly
bounded perturbations resilient with respect to `clusterFixedSet U q Ω ω`. -/
theorem gdsa_finiteDimensional_strong_bpr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ} (hm : 0 < m)
    {U : Fin m → H → H} {α : Fin m → ℝ} (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 2)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    {q : ℕ → ℕ} (hq_pos : ∀ k, 1 ≤ q k) (hq_bdd : BddAbove (Set.range q))
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} (hΩ_ne : ∀ k, (Ω k).Nonempty)
    {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hω_nonneg : ∀ k, ∀ t ∈ Ω k, 0 ≤ ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hne : (clusterFixedSet U q Ω ω).Nonempty)
    (hadm : IsLimsupAdmissible (gdsaOp U q Ω ω))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + rhoFamily (maxStringLen q) hm α - ε)) :
    IsStronglyBoundedPerturbationsResilient (clusterFixedSet U q Ω ω)
      (fun k ↦ krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k)) := by
  have hbpr := gdsa_weak_bpr hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam
  intro _ y₀ β v y hβ hv_bdd hy
  have hexact : ∀ (x₀ : H) (x : ℕ → H),
      x 0 = x₀ ∧ (∀ k, x (k + 1) = krasnoselskiiAvg (lam k) (gdsaOp U q Ω ω k) (x k)) →
      ∃ z ∈ clusterFixedSet U q Ω ω,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := fun _ x ⟨_, hx⟩ ↦
    gdsa_weak_conv hm hα hU hq_pos hq_bdd hΩ_ne hω_nonneg hω_sum hne hadm hε hlam (x := x)
      fun k ↦ by rw [hx k, krasnoselskiiAvg_apply]; module
  obtain ⟨z, hz_mem, hz_weak⟩ := hbpr hexact y₀ β v y hβ hv_bdd hy
  exact ⟨z, hz_mem, MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_weak⟩

end GDSACorollaries

end Papers.arxiv_2507_00717
