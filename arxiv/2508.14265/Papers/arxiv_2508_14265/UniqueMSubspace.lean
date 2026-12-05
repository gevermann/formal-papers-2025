module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, Haixia Zhao, "Almost Maiorana-McFarland Bent Functions",
   arXiv:2508.14265, https://arxiv.org/abs/2508.14265, DOI:
   https://doi.org/10.1109/tit.2025.3614379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14265.AlmostBentCharacterization
public import Papers.arxiv_2508_14265.FourConcatMSubspaces

/-!
# Unique Maximal-Dimension $\mathcal{M}$-Subspaces and Four-Concatenated Vectorial Maps

This module formalizes Subsections 5.1 and 5.2 of Kudin, Pasalic,
Polujan, Zhang, and Zhao, *"Almost Maiorana-McFarland bent functions"* (`arXiv:2508.14265`),
under standard Lean axioms:

1. Second-order derivatives in $\mathcal{GMM}_{m+k}$ and $(P_1^*)$: `secondDeriv_gmmForm_apply`,
   `hasPropP1Star_gmmMap_iff`.
2. Unique maximal-dimension $\mathcal{M}$-subspaces under $(P_1)$ and $(P_1^*)$:
   `unique_mSubspace_and_noLinearStructures_of_hasPropP1`, `erratum_thm52_m_eq_one_false`,
   `mSubspace_finrank_le_of_hasPropP1Star`, `unique_maximal_mSubspace_evenMMForm_iff`,
   `not_mem_mmCompletedClass_of_hasPropP1Star_of_isBentZMod2`.
3. Two-permutation four-concatenations $\sigma_1 \parallel \sigma_1 \parallel
   (\sigma_1 + \sigma_2) \parallel \sigma_1$: `vecFourConcat_two_perm_apply`,
   `isRegularFiber_four_vecFourConcat_two_perm_iff`, `hasPropP1Star_vecFourConcat_two_perm`,
   `not_isTwoFlatPartition_vecFourConcat_two_perm`.
4. Monomial-derived map on $\mathbb{F}_2^6$: `ex55Phi`, `ex55Phi_def`,
   `isProperTwoFlatPartition_ex55Phi`, `not_isTrivialTwoFlatPartition_ex55Phi`,
   `not_hasPropP1Star_ex55Phi`, `secondDeriv_ex55Phi_eq_zero_iff_span_eq`,
   `component_deriv_ne_zero_ex55Phi`, `unique_maximal_mSubspace_ex55Phi`,
   `ex55Phi_mem_gmmClass_sdiff`.
5. Four-concatenated maps $\phi = \sigma_1 \parallel \sigma_2 \parallel \sigma_3 \parallel
   (\sigma_1 + \sigma_2 + \sigma_3)$: `almostMMForm_vecFourConcat_eq_evenFourConcat`,
   `thm56_finrank_le_and_not_mem_mmCompletedClass`, `erratum_thm56_uniqueness_false_m_eq_three`,
   `thm56_unique_maximal_mSubspace_iff`, `exists_bent_thm56_unique_mSubspace_m_eq_four`.

## Main declarations

All 26 public declarations listed above reside in `Papers.arxiv_2508_14265`.

## Source correspondence

Compiled source `Proper_GMMclass_REVISION_V6_no_color.tex`
(`arXiv:2508.14265`):
- Eq. (5.1) (`\label{eq:secdergeneral}`, L996–1000) & Definition 5.1 (`\label{eq: P1ext}`,
  L1007–1013): `secondDeriv_gmmForm_apply`, `BooleanFunction.HasPropP1Star`,
  `hasPropP1Star_gmmMap_iff`.
- Theorem 5.2 (`\label{theo: unique P1}`, L1017–1023) & Theorem 5.3 (`\label{th:uniqueMsubspace}`,
  L1027–1040): `unique_mSubspace_and_noLinearStructures_of_hasPropP1`,
  `erratum_thm52_m_eq_one_false`, `mSubspace_finrank_le_of_hasPropP1Star`,
  `unique_maximal_mSubspace_evenMMForm_iff`,
  `not_mem_mmCompletedClass_of_hasPropP1Star_of_isBentZMod2`.
- Remark 5.4a (`\label{rem:sufficiencyP1*}`, L1045–1048), Remark 5.4b (L1053–1062), &
  Example 5.5 (`\label{ex:monomialpermNEW}`, L1065–1095): `vecFourConcat_two_perm_apply`,
  `isRegularFiber_four_vecFourConcat_two_perm_iff`, `hasPropP1Star_vecFourConcat_two_perm`,
  `not_isTwoFlatPartition_vecFourConcat_two_perm`, `ex55Phi`, `ex55Phi_def`,
  `isProperTwoFlatPartition_ex55Phi`, `not_isTrivialTwoFlatPartition_ex55Phi`,
  `not_hasPropP1Star_ex55Phi`, `secondDeriv_ex55Phi_eq_zero_iff_span_eq`,
  `component_deriv_ne_zero_ex55Phi`, `unique_maximal_mSubspace_ex55Phi`,
  `ex55Phi_mem_gmmClass_sdiff`.
- Theorem 5.6 (`\label{th:Th5extension add1}`, L1101–1157):
  `almostMMForm_vecFourConcat_eq_evenFourConcat`, `thm56_finrank_le_and_not_mem_mmCompletedClass`,
  `erratum_thm56_uniqueness_false_m_eq_three`, `thm56_unique_maximal_mSubspace_iff`,
  `exists_bent_thm56_unique_mSubspace_m_eq_four`.

## Formalization Notes

- **Erratum 2 (Theorem 5.2 omitted $2 \le m$, L1017–1023, `arXiv:2508.14265`)**: At $m = 1$,
  $\pi = \mathrm{id}$ vacuously satisfies $(P_1)$, yet $1$ is a nonzero linear structure of
  $\mathrm{id}$ and $\{0_1\} \times \mathbb{F}_2^1$ is a second $1$-dimensional
  $\mathcal{M}$-subspace of $f(x, y) = xy$ (`erratum_thm52_m_eq_one_false`). Adding $2 \le m$
  repairs Theorem 5.2 (`unique_mSubspace_and_noLinearStructures_of_hasPropP1`).
- **Erratum 3 (Theorem 5.6 intermediate uniqueness claim & hypothesis c quantifier, L1101–1157,
  `arXiv:2508.14265`)**: While $\dim(W) \le m$ and $f \notin \mathcal{M}^\#$ (for bent $f$) hold
  unconditionally (`thm56_finrank_le_and_not_mem_mmCompletedClass`), the proof omits common
  $(m - 1)$-dimensional $\mathcal{M}$-subspaces $V'$ of $f_1, \dots, f_4$ admitting a $1$-bit
  extension (items b–d of Theorem 4.9, plus the $0$-dim item e at $m = 2$). At $m = 3$,
  $\sigma_1(y) = y^6$ on $\mathbb{F}_{2^3}$, $\sigma_2(y) = (0, y_2, y_3)$, $\sigma_3 = \sigma_1 +
  (1, 0, 0)$, $h = 0$ satisfy all hypotheses yet admit a second $3$-dimensional
  $\mathcal{M}$-subspace (`erratum_thm56_uniqueness_false_m_eq_three`). Hypothesis c) also states
  $\sigma_i(y) \ne \sigma_j(y + u)$ with $y$ free rather than function inequality $\sigma_i \ne
  \tau_u \sigma_j$ as used in L1120–1128. `thm56_unique_maximal_mSubspace_iff` states the repaired
  equivalence, and `exists_bent_thm56_unique_mSubspace_m_eq_four` gives a bent $m = 4$ witness.
- **Minor typos**: L1028 writes $y \in \mathbb{F}_2^{m-k}$ instead of $\mathbb{F}_2^{m+k}$;
  L1102 writes $(y, y_{m+1}, y_{m+1})$ instead of $(y, y_{m+1}, y_{m+2})$ and $f_i \in
  \mathcal{B}_m$ instead of $\mathcal{B}_{2m}$.
-/

public section

namespace Papers.arxiv_2508_14265

open BooleanFunction Finset

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)
private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {x y : G}
    (h : x + y = 0) : x = y := by simpa [add_assoc, add_self_zmod2] using congrArg (· + y) h
private lemma secondDeriv_add_right_arg_apply {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] (u w₁ w₂ : V) (f : V → W) (x : V) :
    secondDeriv u (w₁ + w₂) f x = secondDeriv u w₁ f (x + w₂) + secondDeriv u w₂ f x := by
  simp only [secondDeriv_apply]
  rw [show x + w₂ + w₁ + u = x + (w₁ + w₂) + u by abel, show x + w₂ + w₁ = x + (w₁ + w₂) by abel,
    show x + w₂ + u = x + u + w₂ by abel]
  calc _ = f (x + (w₁ + w₂) + u) + f (x + u) + f (x + (w₁ + w₂)) + f x +
        (f (x + u + w₂) + f (x + u + w₂)) + (f (x + w₂) + f (x + w₂)) := by
          rw [add_self_zmod2, add_self_zmod2, add_zero, add_zero]
    _ = _ := by abel

/-! ### Second-Order Derivatives in $\mathcal{GMM}_{m+k}$ and Property $(P_1^*)$ -/

/-- Second-order directional derivative formula for generalized Maiorana–McFarland Boolean
functions $f(x, y) = x \cdot \phi(y) + h(y)$ on $\mathbb{F}_2^{m-k} \times \mathbb{F}_2^{m+k}$. -/
theorem secondDeriv_gmmForm_apply {m k : ℕ} (hk : k ≤ m)
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    (a₁ b₁ x : Fin (m - k) → ZMod 2) (a₂ b₂ y : Fin (m + k) → ZMod 2) :
    secondDeriv (evenBlockEquiv m k hk (a₁, a₂)) (evenBlockEquiv m k hk (b₁, b₂))
        (evenMMForm hk φ h) (evenBlockEquiv m k hk (x, y)) =
      dotProduct x (secondDeriv a₂ b₂ φ y) + dotProduct a₁ (firstDeriv b₂ φ (y + a₂)) +
        dotProduct b₁ (firstDeriv a₂ φ (y + b₂)) + secondDeriv a₂ b₂ h y :=
  secondDeriv_evenMMForm hk φ h a₁ b₁ x a₂ b₂ y
/-- Equivalence characterizing property $(P_1^*)$ for $\phi : \mathbb{F}_2^{m+k} \to
\mathbb{F}_2^{m-k}$: all second-order directional derivatives $D_v D_w \phi$ along linearly
independent directions $v, w \in \mathbb{F}_2^{m+k}$ are nonzero. -/
theorem hasPropP1Star_gmmMap_iff {m k : ℕ}
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) :
    HasPropP1Star φ ↔
      ∀ v w : Fin (m + k) → ZMod 2, LinearIndependent (ZMod 2) ![v, w] → secondDeriv v w φ ≠ 0 :=
  hasPropP1Star_iff

/-! ### Unique Maximal-Dimension $\mathcal{M}$-Subspaces under $(P_1)$ and $(P_1^*)$ -/

/-- For $m \ge 2$ and every $(P_1)$ permutation $\pi$ of $\mathbb{F}_2^m$, $\pi$ has no nonzero
linear structures and $\mathbb{F}_2^m \times \{0_m\}$ is the unique $m$-dimensional
$\mathcal{M}$-subspace of $f(x, y) = x \cdot \pi(y) + h(y)$ for every $h$. -/
theorem unique_mSubspace_and_noLinearStructures_of_hasPropP1 {m : ℕ} (hm : 2 ≤ m)
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hbij : Function.Bijective π)
    (hπ : HasPropP1 π) (h : (Fin m → ZMod 2) → ZMod 2) :
    HasNoNonzeroLinearStructures π ∧
      ∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2), Module.finrank (ZMod 2) V = m →
        (IsMSubspace (equalMMForm π h) V ↔ V = canonicalEqualMSubspace m) :=
  ⟨hasNoNonzeroLinearStructures_of_hasPropP1 hm hπ, fun _ hdim ↦
    ⟨fun hV ↦ eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective hm hπ hbij h hdim hV,
      fun hEq ↦ hEq ▸ isMSubspace_canonicalEqualMSubspace_equalMMForm π h⟩⟩
/-- Sharpness counterexample at $m = 1$: the identity permutation on $\mathbb{F}_2^1$ is bijective
and satisfies $(P_1)$ vacuously, yet possesses a nonzero linear structure and
$f(x, y) = x \cdot \mathrm{id}(y)$ admits a $1$-dimensional $\mathcal{M}$-subspace distinct from
$\mathbb{F}_2^1 \times \{0_1\}$. -/
theorem erratum_thm52_m_eq_one_false :
    Function.Bijective (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) ∧
      HasPropP1 (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) ∧
      ¬ HasNoNonzeroLinearStructures (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) ∧
      ∃ V : Submodule (ZMod 2) (Fin (2 * 1) → ZMod 2), Module.finrank (ZMod 2) V = 1 ∧
        IsMSubspace (equalMMForm (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 0) V ∧
        V ≠ canonicalEqualMSubspace 1 :=
  hasPropP1_id_fin_one_and_exists_ne_canonicalEqualMSubspace
/-- Every $\mathcal{M}$-subspace $V$ of $f(x, y) = x \cdot \phi(y) + h(y)$ on $\mathbb{F}_2^{2m}$
($0 < k < m$) has dimension at most $m - k$ whenever $\phi$ satisfies $(P_1^*)$. -/
theorem mSubspace_finrank_le_of_hasPropP1Star {m k : ℕ} (hk0 : 0 < k) (hk : k < m)
    {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)} (hφ : HasPropP1Star φ)
    (h : (Fin (m + k) → ZMod 2) → ZMod 2) (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2))
    (hV : IsMSubspace (evenMMForm (Nat.le_of_lt hk) φ h) V) : Module.finrank (ZMod 2) V ≤ m - k :=
  finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm hk (by have := hk0; omega) hφ h hV
/-- Hyperplane-orthogonality characterization of uniqueness of the canonical $(m - k)$-dimensional
$\mathcal{M}$-subspace $\mathbb{F}_2^{m-k} \times \{0_{m+k}\}$ of
$f(x, y) = x \cdot \phi(y) + h(y)$ ($k < m$) when $\phi$ satisfies $(P_1^*)$. -/
theorem unique_maximal_mSubspace_evenMMForm_iff {m k : ℕ} (hk : k < m)
    {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)} (hφ : HasPropP1Star φ)
    (h : (Fin (m + k) → ZMod 2) → ZMod 2) :
    (∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2), Module.finrank (ZMod 2) V = m - k →
      (IsMSubspace (evenMMForm (Nat.le_of_lt hk) φ h) V ↔
        V = canonicalEvenMSubspace m k (Nat.le_of_lt hk))) ↔
      ¬ ∃ (b₂ : Fin (m + k) → ZMod 2) (U : Submodule (ZMod 2) (Fin (m - k) → ZMod 2)),
        b₂ ≠ 0 ∧ Module.finrank (ZMod 2) U = m - k - 1 ∧
          ∀ u ∈ U, ∀ y : Fin (m + k) → ZMod 2, dotProduct u (firstDeriv b₂ φ y) = 0 := by
  have hiff := unique_canonicalEvenMSubspace_evenMMForm_iff hk hφ h
  exact ⟨fun hall ↦ hiff.mp fun V hdim hV ↦ (hall V hdim).mp hV, fun hno V hdim ↦
    ⟨fun hV ↦ hiff.mpr hno V hdim hV,
      fun hEq ↦ hEq ▸ isMSubspace_canonicalEvenMSubspace_evenMMForm (Nat.le_of_lt hk) φ h⟩⟩
/-- Any bent Boolean function $f(x, y) = x \cdot \phi(y) + h(y)$ in $\mathcal{GMM}_{m+k}$
($0 < k < m$) whose mapping $\phi$ satisfies $(P_1^*)$ lies outside $\mathcal{M}^\#$. -/
theorem not_mem_mmCompletedClass_of_hasPropP1Star_of_isBentZMod2 {m k : ℕ}
    (hk0 : 0 < k) (hk : k < m) {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)}
    (hφ : HasPropP1Star φ) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    (hbent : IsBentZMod2 (evenMMForm (Nat.le_of_lt hk) φ h)) :
    evenMMForm (Nat.le_of_lt hk) φ h ∉ mmCompletedClass m := by
  rw [dillon_mem_mmCompletedClass_iff hbent]; rintro ⟨U, hdim, hU⟩
  have hle := mSubspace_finrank_le_of_hasPropP1Star hk0 hk hφ h U hU; omega

/-! ### Two-Permutation Four-Concatenations $\sigma_1 \parallel \sigma_1 \parallel (\sigma_1 +
\sigma_2) \parallel \sigma_1$ -/

/-- Pointwise evaluation formula $\phi(y, y_{m+1}, y_{m+2}) = \sigma_1(y) +
y_{m+1}(y_{m+2} + 1)\sigma_2(y)$ for $\phi = \sigma_1 \parallel \sigma_1 \parallel
(\sigma_1 + \sigma_2) \parallel \sigma_1$. -/
theorem vecFourConcat_two_perm_apply {m : ℕ} (σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (y : Fin m → ZMod 2) (z₁ z₂ : ZMod 2) :
    vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁ (fourConcatVec y z₁ z₂) = σ₁ y + (z₁ * (z₂ + 1)) • σ₂ y := by
  rcases zmod2_eq_zero_or_one z₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one z₂ with rfl | rfl
    <;> simp [vecFourConcat_fourConcatVec_zero_zero, vecFourConcat_fourConcatVec_zero_one,
      vecFourConcat_fourConcatVec_one_zero, vecFourConcat_fourConcatVec_one_one]

/-- For a permutation $\sigma_1$ and a mapping $\sigma_2$ on $\mathbb{F}_2^m$, the
four-concatenated map $\phi = \sigma_1 \parallel \sigma_1 \parallel (\sigma_1 + \sigma_2)
\parallel \sigma_1$ is $4$-to-$1$ if and only if $\sigma_1 + \sigma_2$ is a permutation of
$\mathbb{F}_2^m$. -/
theorem isRegularFiber_four_vecFourConcat_two_perm_iff {m : ℕ}
    {σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hσ₁ : Function.Bijective σ₁) :
    IsRegularFiber 4 (vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁) ↔ Function.Bijective (σ₁ + σ₂) := by
  classical
  let φ := vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁
  have hcard1 : ∀ π : (Fin m → ZMod 2) → (Fin m → ZMod 2), Function.Bijective π →
      ∀ b, (fiberFinset π b).card = 1 :=
    fun π hπ b ↦ card_fiberFinset_of_isRegularFiber (isRegularFiber_one_of_bijective hπ) b
  have hslice : ∀ b, (fiberFinset φ b).card =
      3 * (fiberFinset σ₁ b).card + (fiberFinset (σ₁ + σ₂) b).card := fun b ↦ by
    simp only [fiberFinset_def, Finset.card_filter]; rw [sum_univ_fourConcat]
    simp only [φ, vecFourConcat_fourConcatVec_zero_zero, vecFourConcat_fourConcatVec_zero_one,
      vecFourConcat_fourConcatVec_one_zero, vecFourConcat_fourConcatVec_one_one]; omega
  rw [isRegularFiber_iff_card_fiberFinset]
  refine ⟨fun hreg ↦ (Finite.injective_iff_bijective).mp fun y₁ y₂ heq ↦ ?_, fun hbij b ↦ ?_⟩
  · by_contra hne
    have hle := Finset.card_le_card (show ({y₁, y₂} : Finset _) ⊆ fiberFinset (σ₁ + σ₂) _ from
      fun y hy ↦ mem_fiberFinset_iff.mpr <| by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl; exacts [rfl, heq.symm])
    have h1 := hreg ((σ₁ + σ₂) y₁)
    rw [hslice, hcard1 σ₁ hσ₁] at h1; rw [Finset.card_pair hne] at hle; omega
  · rw [hslice, hcard1 σ₁ hσ₁, hcard1 _ hbij]

private lemma not_firstDeriv_eq_zero_of_bijective {m : ℕ}
    {σ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hσ : Function.Bijective σ)
    {a : Fin m → ZMod 2} (ha : a ≠ 0) : firstDeriv a σ ≠ 0 := fun hfd ↦
  ha (hσ.injective (eq_of_add_eq_zero_zmod2 (by simpa [firstDeriv_apply] using congrFun hfd 0)))
private lemma secondDeriv_vecFourConcat_two_perm_zero_zero_right {m : ℕ}
    (σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (a b : Fin m → ZMod 2) (w₁ w₂ : ZMod 2)
    (hsd : secondDeriv (fourConcatVec a 0 0) (fourConcatVec b w₁ w₂)
      (vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁) = 0)
    (hw : (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0) ∨ (w₁ = 1 ∧ w₂ = 1)) : firstDeriv a σ₂ = 0 := by
  have hc : ∀ x y z : Fin m → ZMod 2, (x + y) + (x + (y + z)) = z := fun x y z ↦ by
    calc (x + y) + (x + (y + z)) = (x + x) + (y + y) + z := by abel
      _ = z := by rw [add_self_zmod2, add_self_zmod2, zero_add, zero_add]
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> funext y
  · have h0 := congrFun hsd (fourConcatVec y 0 0); have h1 := congrFun hsd (fourConcatVec y 1 0)
    rw [secondDeriv_vecFourConcat_zero_zero_zero_one, vecFourConcat_fourConcatVec_zero_zero,
      Pi.zero_apply] at h0
    rw [secondDeriv_vecFourConcat_zero_zero_zero_one, vecFourConcat_fourConcatVec_one_zero,
      Pi.zero_apply, firstDeriv_add_right, Pi.add_apply] at h1
    simpa [hc] using congrArg₂ (· + ·) h0 h1
  · have hbb : y + b + b = y := by rw [add_assoc, add_self_zmod2, add_zero]
    have h0 := congrFun hsd (fourConcatVec (y + b) 0 1)
    have h1 := congrFun hsd (fourConcatVec (y + b) 0 0)
    rw [secondDeriv_vecFourConcat_zero_zero_one_zero, vecFourConcat_fourConcatVec_zero_one,
      Pi.zero_apply, hbb] at h0
    rw [secondDeriv_vecFourConcat_zero_zero_one_zero, vecFourConcat_fourConcatVec_zero_zero,
      Pi.zero_apply, firstDeriv_add_right, Pi.add_apply, hbb] at h1
    have hs := congrArg₂ (· + ·) h0 h1
    rwa [add_zero, show (firstDeriv a σ₁ y + firstDeriv a σ₂ y) + firstDeriv a σ₁ (y + b) =
      firstDeriv a σ₁ y + (firstDeriv a σ₁ (y + b) + firstDeriv a σ₂ y) by abel, hc] at hs
  · have h0 := congrFun hsd (fourConcatVec y 0 0); have h1 := congrFun hsd (fourConcatVec y 1 0)
    rw [secondDeriv_vecFourConcat_zero_zero_one_one, vecFourConcat_fourConcatVec_zero_zero,
      Pi.zero_apply] at h0
    rw [secondDeriv_vecFourConcat_zero_zero_one_one, vecFourConcat_fourConcatVec_one_zero,
      Pi.zero_apply, firstDeriv_add_right, Pi.add_apply] at h1
    simpa [hc] using congrArg₂ (· + ·) h0 h1
private lemma secondDeriv_vecFourConcat_two_perm_zero_one_one_zero {m : ℕ} (hm : 1 ≤ m)
    {σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hσ₂ : Function.Bijective σ₂)
    (a b : Fin m → ZMod 2) :
    secondDeriv (fourConcatVec a 0 1) (fourConcatVec b 1 0)
      (vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁) ≠ 0 := by
  intro hsd
  have h0 : ∀ y, secondDeriv a b σ₁ y + σ₂ (y + b) = 0 := fun y ↦ by
    have hy := congrFun hsd (fourConcatVec y 0 0)
    rw [secondDeriv_vecFourConcat_zero_one_one_zero_zero_zero, Pi.add_apply, Pi.zero_apply] at hy
    rw [secondDeriv_apply, show y + b + a = y + a + b by abel]
    calc _ = σ₁ y + σ₁ (y + a) + (σ₁ (y + b) + σ₂ (y + b)) + σ₁ (y + a + b) := by abel
      _ = 0 := hy
  have hper : ∀ y, σ₂ (y + a + b) = σ₂ (y + b) := fun y ↦ by
    have hs : secondDeriv a b σ₁ (y + a) = secondDeriv a b σ₁ y := by
      simp only [secondDeriv_apply]
      rw [show y + a + b + a = y + b + (a + a) by abel, add_assoc y a a, add_self_zmod2, add_zero,
        add_zero, show y + a + b = y + b + a by abel]; abel
    rw [(eq_of_add_eq_zero_zmod2 (h0 (y + a))).symm, (eq_of_add_eq_zero_zmod2 (h0 y)).symm, hs]
  have ha0 : a = 0 := by
    simpa [add_assoc, add_self_zmod2] using congrArg (· + b) (hσ₂.injective (hper 0))
  subst ha0
  have hσ₂_0 : ∀ y, σ₂ y = 0 := fun y ↦ by
    have hy := h0 (y + b)
    rwa [secondDeriv_zero_left, Pi.zero_apply, zero_add, add_assoc, add_self_zmod2,
      add_zero] at hy
  let e₀ : Fin m → ZMod 2 := Pi.single ⟨0, hm⟩ 1
  exact (fun h ↦ by simpa [e₀] using congr_fun h ⟨0, hm⟩)
    (hσ₂.injective ((hσ₂_0 e₀).trans (hσ₂_0 0).symm))

/-- If $\sigma_1, \sigma_2 : \mathbb{F}_2^m \to \mathbb{F}_2^m$ ($m \ge 1$) with $\sigma_2$ a
permutation and $\sigma_1$ having property $(P_1)$, then
$\phi = \sigma_1 \parallel \sigma_1 \parallel (\sigma_1 + \sigma_2) \parallel \sigma_1$
satisfies property $(P_1^*)$. -/
theorem hasPropP1Star_vecFourConcat_two_perm {m : ℕ} (hm : 1 ≤ m)
    {σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hσ₂ : Function.Bijective σ₂) (hP1 : HasPropP1 σ₁) :
    HasPropP1Star (vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁) := by
  rw [hasPropP1Star_iff_forall_ne]; intro u w hu hw huw hsd
  rw [← fourConcatVec_eta u] at hu huw hsd; rw [← fourConcatVec_eta w] at hw huw hsd
  generalize fourConcatHead u = a at hu huw hsd; generalize fourConcatBit1 u = u₁ at hu huw hsd
  generalize fourConcatBit2 u = u₂ at hu huw hsd; generalize fourConcatHead w = b at hw huw hsd
  generalize fourConcatBit1 w = w₁ at hw huw hsd; generalize fourConcatBit2 w = w₂ at hw huw hsd
  let φ := vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁
  have hZ : ∀ x y b₁ b₂, x ≠ 0 → ((b₁ = 0 ∧ b₂ = 1) ∨ (b₁ = 1 ∧ b₂ = 0) ∨ (b₁ = 1 ∧ b₂ = 1)) →
      secondDeriv (fourConcatVec x 0 0) (fourConcatVec y b₁ b₂) φ ≠ 0 :=
    fun x y b₁ b₂ hx hb h0 ↦ not_firstDeriv_eq_zero_of_bijective hσ₂ hx
      (secondDeriv_vecFourConcat_two_perm_zero_zero_right σ₁ σ₂ x y b₁ b₂ h0 hb)
  have hP : ∀ (x y : Fin m → ZMod 2) (b₁ b₂ : ZMod 2),
      fourConcatVec x b₁ b₂ ≠ fourConcatVec y b₁ b₂ → x + y ≠ 0 :=
    fun _ _ _ _ hne h0 ↦ hne (by rw [eq_of_add_eq_zero_zmod2 h0])
  have hN : ∀ x : Fin m → ZMod 2, fourConcatVec x 0 0 ≠ 0 → x ≠ 0 :=
    fun _ hx h0 ↦ hx (by simp [h0])
  have hsd_ab : secondDeriv (fourConcatVec a u₁ u₂)
      (fourConcatVec (a + b) (u₁ + w₁) (u₂ + w₂)) φ = 0 := by
    rw [← add_fourConcatVec]; ext z
    rw [secondDeriv_add_right_arg_apply, secondDeriv_self, Pi.zero_apply, zero_add, hsd,
      Pi.zero_apply]
  have hsd_ba : secondDeriv (fourConcatVec b w₁ w₂)
      (fourConcatVec (a + b) (u₁ + w₁) (u₂ + w₂)) φ = 0 := by
    rw [← add_fourConcatVec]; ext z
    rw [add_comm (fourConcatVec a u₁ u₂), secondDeriv_add_right_arg_apply, secondDeriv_self,
      Pi.zero_apply, zero_add, secondDeriv_comm, hsd, Pi.zero_apply]
  have h01 := secondDeriv_vecFourConcat_two_perm_zero_one_one_zero (σ₁ := σ₁) hm hσ₂
  rcases zmod2_eq_zero_or_one u₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one u₂ with rfl | rfl
    <;> rcases zmod2_eq_zero_or_one w₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one w₂ with rfl | rfl
  · exact (hasPropP1_iff_forall_ne.mp hP1) a b (hN a hu) (hN b hw) (fun h ↦ huw (by rw [h]))
      (funext fun y ↦ by simpa [secondDeriv_vecFourConcat_zero_zero,
        vecFourConcat_fourConcatVec_zero_zero] using congrFun hsd (fourConcatVec y 0 0))
  · exact hZ a b 0 1 (hN a hu) (Or.inl ⟨rfl, rfl⟩) hsd
  · exact hZ a b 1 0 (hN a hu) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hsd
  · exact hZ a b 1 1 (hN a hu) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hsd
  · rw [secondDeriv_comm] at hsd; exact hZ b a 0 1 (hN b hw) (Or.inl ⟨rfl, rfl⟩) hsd
  · rw [secondDeriv_comm, zero_add, add_self_zmod2] at hsd_ab
    exact hZ (a + b) a 0 1 (hP a b 0 1 huw) (Or.inl ⟨rfl, rfl⟩) hsd_ab
  · exact h01 a b hsd
  · rw [zero_add, add_self_zmod2] at hsd_ab; exact h01 a (a + b) hsd_ab
  · rw [secondDeriv_comm] at hsd; exact hZ b a 1 0 (hN b hw) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hsd
  · rw [secondDeriv_comm] at hsd; exact h01 b a hsd
  · rw [secondDeriv_comm, add_self_zmod2, zero_add] at hsd_ab
    exact hZ (a + b) a 1 0 (hP a b 1 0 huw) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hsd_ab
  · rw [secondDeriv_comm, add_self_zmod2, zero_add] at hsd_ab; exact h01 (a + b) a hsd_ab
  · rw [secondDeriv_comm] at hsd; exact hZ b a 1 1 (hN b hw) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hsd
  · rw [add_zero, add_self_zmod2] at hsd_ba; exact h01 b (a + b) hsd_ba
  · rw [secondDeriv_comm, add_self_zmod2, add_zero] at hsd_ba; exact h01 (a + b) b hsd_ba
  · rw [secondDeriv_comm, add_self_zmod2] at hsd_ab
    exact hZ (a + b) a 1 1 (hP a b 1 1 huw) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hsd_ab

/-- For permutations $\sigma_1, \sigma_2$ of $\mathbb{F}_2^m$ ($m \ge 1$), the four-concatenated
map $\phi = \sigma_1 \parallel \sigma_1 \parallel (\sigma_1 + \sigma_2) \parallel \sigma_1$ never
induces a partition of $\mathbb{F}_2^{m+2}$ into $2$-dimensional affine flats. -/
theorem not_isTwoFlatPartition_vecFourConcat_two_perm {m : ℕ} (hm : 1 ≤ m)
    {σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hσ₁ : Function.Bijective σ₁) (hσ₂ : Function.Bijective σ₂) :
    ¬ IsTwoFlatPartition (vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁) := by
  classical
  intro hpart; let φ := vecFourConcat σ₁ σ₁ (σ₁ + σ₂) σ₁
  have hbij12 := (isRegularFiber_four_vecFourConcat_two_perm_iff hσ₁).mp
    (isRegularFiber_four_of_isTwoFlatPartition hpart)
  obtain ⟨a, ha_ne⟩ : ∃ a : Fin m → ZMod 2, σ₂ a ≠ 0 := by
    by_cases h0 : σ₂ 0 = 0
    · exact ⟨Pi.single ⟨0, hm⟩ 1, fun h1 ↦ (fun h ↦ by simpa using congr_fun h ⟨0, hm⟩)
        (hσ₂.injective (h1.trans h0.symm))⟩
    · exact ⟨0, h0⟩
  obtain ⟨a', ha'⟩ := hbij12.surjective (σ₁ a)
  have ha'_ne : a' ≠ a := fun h ↦ ha_ne <| by
    rw [h, Pi.add_apply] at ha'; simpa [← add_assoc, add_self_zmod2] using congrArg (σ₁ a + ·) ha'
  let p₁ := fourConcatVec a 0 0; let p₂ := fourConcatVec a 0 1
  let p₃ := fourConcatVec a' 1 0; let p₄ := fourConcatVec a 1 1
  let S : Finset (Fin (m + 2) → ZMod 2) := {p₁, p₂, p₃, p₄}
  have hp12 : p₁ ≠ p₂ := fun h ↦ zero_ne_one (fourConcatVec_inj.mp h).2.2
  have hp13 : p₁ ≠ p₃ := fun h ↦ ha'_ne (fourConcatVec_inj.mp h).1.symm
  have hp14 : p₁ ≠ p₄ := fun h ↦ zero_ne_one (fourConcatVec_inj.mp h).2.1
  have hp23 : p₂ ≠ p₃ := fun h ↦ ha'_ne (fourConcatVec_inj.mp h).1.symm
  have hp24 : p₂ ≠ p₄ := fun h ↦ zero_ne_one (fourConcatVec_inj.mp h).2.1
  have hp34 : p₃ ≠ p₄ := fun h ↦ ha'_ne (fourConcatVec_inj.mp h).1
  have hfib_eq : fiberFinset φ (σ₁ a) = S :=
    (Finset.eq_of_subset_of_card_le (fun z hz ↦ mem_fiberFinset_iff.mpr <| by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact vecFourConcat_fourConcatVec_zero_zero σ₁ σ₁ (σ₁ + σ₂) σ₁ a
      · exact vecFourConcat_fourConcatVec_zero_one σ₁ σ₁ (σ₁ + σ₂) σ₁ a
      · exact (vecFourConcat_fourConcatVec_one_zero σ₁ σ₁ (σ₁ + σ₂) σ₁ a').trans ha'
      · exact vecFourConcat_fourConcatVec_one_one σ₁ σ₁ (σ₁ + σ₂) σ₁ a) (by
      rw [(isTwoFlatPartition_iff_card_four_and_sum_zero.mp hpart (σ₁ a)).1]
      simp [S, hp12, hp13, hp14, hp23, hp24, hp34])).symm
  have hsum0 := (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hpart (σ₁ a)).2
  rw [hfib_eq, show ∑ y ∈ S, y = fourConcatVec (a + a') 0 0 by
    dsimp [S]; rw [Finset.sum_insert (by simp [hp12, hp13, hp14]),
      Finset.sum_insert (by simp [hp23, hp24]), Finset.sum_pair hp34]
    simp only [p₁, p₂, p₃, p₄, add_fourConcatVec]
    rw [show a + (a + (a' + a)) = (a + a) + (a + a') by abel, add_self_zmod2, zero_add,
      show (0 : ZMod 2) + (0 + (1 + 1)) = 0 by decide,
      show (0 : ZMod 2) + (1 + (0 + 1)) = 0 by decide]] at hsum0
  exact ha'_ne (eq_of_add_eq_zero_zmod2 (fourConcatVec_inj.mp (hsum0.trans
    fourConcatVec_zero.symm)).1).symm

/-! ### Sufficiency vs. Necessity of $(P_1^*)$ via the Monomial-Derived Map on $\mathbb{F}_2^6$ -/

/-- Explicit $4$-coordinate algebraic normal form of the monomial-derived mapping
$\phi : \mathbb{F}_2^6 \to \mathbb{F}_2^4$ constructed from $\sigma_i(x) = \alpha_i x^7$ on
$\mathbb{F}_{2^4}$. -/
def ex55Phi (y : Fin 6 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![y 1 + y 1 * y 2 + y 3 + y 0 * y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3 +
    y 2 * y 4 + y 1 * y 2 * y 4 + y 0 * y 3 * y 4 + y 1 * y 3 * y 4 + y 0 * y 1 * y 3 * y 4 +
    y 0 * y 2 * y 3 * y 4 + y 0 * y 5 + y 1 * y 5 + y 0 * y 2 * y 5 + y 0 * y 1 * y 2 * y 5 +
    y 3 * y 5 + y 0 * y 3 * y 5 + y 1 * y 3 * y 5 + y 0 * y 1 * y 3 * y 5 +
    y 0 * y 2 * y 3 * y 5 + y 1 * y 2 * y 3 * y 5,
   y 0 * y 1 + y 2 + y 0 * y 2 + y 3 + y 0 * y 3 + y 0 * y 2 * y 3 + y 0 * y 4 + y 2 * y 4 +
    y 0 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 0 * y 1 * y 3 * y 4 + y 2 * y 3 * y 4 +
    y 0 * y 2 * y 3 * y 4 + y 0 * y 5 + y 0 * y 2 * y 5 + y 1 * y 2 * y 5 +
    y 0 * y 1 * y 2 * y 5 + y 0 * y 3 * y 5 + y 1 * y 3 * y 5 + y 2 * y 3 * y 5,
   y 0 + y 1 + y 2 + y 0 * y 2 + y 1 * y 2 + y 0 * y 1 * y 2 + y 3 + y 1 * y 2 * y 3 + y 0 * y 4 +
    y 0 * y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 3 * y 4 +
    y 1 * y 3 * y 4 + y 2 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4 + y 0 * y 1 * y 5 + y 2 * y 5 +
    y 0 * y 2 * y 5 + y 3 * y 5 + y 0 * y 3 * y 5 + y 0 * y 2 * y 3 * y 5,
   y 0 + y 1 + y 0 * y 2 + y 0 * y 1 * y 2 + y 3 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 +
    y 0 * y 2 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 0 * y 1 * y 4 +
    y 1 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 0 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4 +
    y 1 * y 2 * y 3 * y 4 + y 0 * y 5 + y 1 * y 5 + y 2 * y 5 + y 0 * y 2 * y 5 +
    y 1 * y 2 * y 5 + y 0 * y 1 * y 2 * y 5 + y 3 * y 5 + y 1 * y 2 * y 3 * y 5]

/-- Definitional unfolding of `ex55Phi`. -/
lemma ex55Phi_def (y : Fin 6 → ZMod 2) : ex55Phi y =
    ![y 1 + y 1 * y 2 + y 3 + y 0 * y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3 +
      y 2 * y 4 + y 1 * y 2 * y 4 + y 0 * y 3 * y 4 + y 1 * y 3 * y 4 + y 0 * y 1 * y 3 * y 4 +
      y 0 * y 2 * y 3 * y 4 + y 0 * y 5 + y 1 * y 5 + y 0 * y 2 * y 5 + y 0 * y 1 * y 2 * y 5 +
      y 3 * y 5 + y 0 * y 3 * y 5 + y 1 * y 3 * y 5 + y 0 * y 1 * y 3 * y 5 +
      y 0 * y 2 * y 3 * y 5 + y 1 * y 2 * y 3 * y 5,
     y 0 * y 1 + y 2 + y 0 * y 2 + y 3 + y 0 * y 3 + y 0 * y 2 * y 3 + y 0 * y 4 + y 2 * y 4 +
      y 0 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 0 * y 1 * y 3 * y 4 + y 2 * y 3 * y 4 +
      y 0 * y 2 * y 3 * y 4 + y 0 * y 5 + y 0 * y 2 * y 5 + y 1 * y 2 * y 5 +
      y 0 * y 1 * y 2 * y 5 + y 0 * y 3 * y 5 + y 1 * y 3 * y 5 + y 2 * y 3 * y 5,
     y 0 + y 1 + y 2 + y 0 * y 2 + y 1 * y 2 + y 0 * y 1 * y 2 + y 3 + y 1 * y 2 * y 3 +
      y 0 * y 4 + y 0 * y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 +
      y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4 + y 0 * y 1 * y 5 +
      y 2 * y 5 + y 0 * y 2 * y 5 + y 3 * y 5 + y 0 * y 3 * y 5 + y 0 * y 2 * y 3 * y 5,
     y 0 + y 1 + y 0 * y 2 + y 0 * y 1 * y 2 + y 3 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 +
      y 0 * y 2 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 0 * y 1 * y 4 +
      y 1 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 0 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4 +
      y 1 * y 2 * y 3 * y 4 + y 0 * y 5 + y 1 * y 5 + y 2 * y 5 + y 0 * y 2 * y 5 +
      y 1 * y 2 * y 5 + y 0 * y 1 * y 2 * y 5 + y 3 * y 5 + y 1 * y 2 * y 3 * y 5] := by rfl

/-- `ex55Phi` induces a proper partition of $\mathbb{F}_2^6$ into $2$-dimensional affine
subspaces. -/
theorem isProperTwoFlatPartition_ex55Phi : IsProperTwoFlatPartition ex55Phi := by
  rw [isProperTwoFlatPartition_iff_forall_ne_zero, isTwoFlatPartition_iff_card_four_and_sum_zero]
  simp only [fiberFinset_def]; decide

/-- The $2$-flat fiber partition induced by `ex55Phi` is non-trivial: its fibers are not cosets of
a single $2$-dimensional linear subspace of $\mathbb{F}_2^6$. -/
theorem not_isTrivialTwoFlatPartition_ex55Phi : ¬ IsTrivialTwoFlatPartition ex55Phi := by
  rw [isTrivialTwoFlatPartition_def]; rintro ⟨W, hdim, hrange⟩
  have hneW : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneW
  obtain ⟨y, hy⟩ :=
    (isProperTwoFlatPartition_iff_forall_ne_zero.mp isProperTwoFlatPartition_ex55Phi).2 v hv0
  have hy_mem : {z : Fin 6 → ZMod 2 | ex55Phi z = ex55Phi y} ∈
      Set.range (fun a ↦ {z : Fin 6 → ZMod 2 | ex55Phi z = a}) := ⟨ex55Phi y, rfl⟩
  rw [hrange] at hy_mem; rcases hy_mem with ⟨c, hc⟩; dsimp only at hc
  rcases (by rw [hc]; exact rfl : y ∈ (c + ·) '' (W : Set (Fin 6 → ZMod 2))) with ⟨w, hwW, hw_eq⟩
  have hyv : y + v ∈ (c + ·) '' (W : Set (Fin 6 → ZMod 2)) :=
    ⟨w + v, W.add_mem hwW hvW, by rw [← hw_eq, add_assoc]⟩
  rw [hc] at hyv; exact hy hyv

/-- `ex55Phi` fails property $(P_1^*)$: its second-order directional derivative along
$(0, 0, 0, 0, 1, 0)$ and $(0, 0, 0, 0, 0, 1)$ vanishes identically. -/
theorem not_hasPropP1Star_ex55Phi : ¬ HasPropP1Star ex55Phi := by
  rw [hasPropP1Star_iff_forall_ne]; push Not
  exact ⟨![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], by decide, by decide, by decide,
    by ext y i; revert y i; decide⟩

private def encodeFin6 (y : Fin 6 → ZMod 2) : Nat :=
  (y 0).val + 2 * (y 1).val + 4 * (y 2).val + 8 * (y 3).val + 16 * (y 4).val + 32 * (y 5).val
private def decodeFin6 (n : Nat) : Fin 6 → ZMod 2 :=
  ![(n % 2 : ℕ), ((n / 2) % 2 : ℕ), ((n / 4) % 2 : ℕ),
    ((n / 8) % 2 : ℕ), ((n / 16) % 2 : ℕ), ((n / 32) % 2 : ℕ)]
private def encodeFin4 (a : Fin 4 → ZMod 2) : Nat :=
  (a 0).val + 2 * (a 1).val + 4 * (a 2).val + 8 * (a 3).val
private def ex55PhiCode (n : Nat) : Nat :=
  ((0xa27adc4a953ceb0c >>> n) &&& 1) + 2 * ((0x53e8f1928fa22dd8 >>> n) &&& 1) +
    4 * ((0x953c64aeb8e44976 >>> n) &&& 1) + 8 * ((0x1a9e7e3053e83746 >>> n) &&& 1)
private def ex55WitnessList : List Nat := [0, 1, 2, 4, 8, 16, 32, 45]
private lemma encodeFin6_lt (y : Fin 6 → ZMod 2) : encodeFin6 y < 64 := by
  have := (y 0).val_lt; have := (y 1).val_lt; have := (y 2).val_lt; have := (y 3).val_lt
  have := (y 4).val_lt; have := (y 5).val_lt; dsimp [encodeFin6]; omega
private lemma encodeFin4_lt (a : Fin 4 → ZMod 2) : encodeFin4 a < 16 := by
  have := (a 0).val_lt; have := (a 1).val_lt; have := (a 2).val_lt; have := (a 3).val_lt
  dsimp [encodeFin4]; omega
private lemma encodeFin6_decodeFin6 (n : Fin 64) : encodeFin6 (decodeFin6 n.val) = n.val := by
  revert n; decide
private lemma decodeFin6_encodeFin6 (y : Fin 6 → ZMod 2) : decodeFin6 (encodeFin6 y) = y := by
  revert y; decide
private lemma encodeFin6_add (y z : Fin 6 → ZMod 2) :
    encodeFin6 (y + z) = encodeFin6 y ^^^ encodeFin6 z := by
  have hbit : ∀ a b : ZMod 2, (a + b).val = a.val ^^^ b.val := by decide
  have hstep : ∀ a b c d : Nat, a < 2 → c < 2 →
      (a + 2 * b) ^^^ (c + 2 * d) = (a ^^^ c) + 2 * (b ^^^ d) := fun a b c d ha hc ↦ by
    apply Nat.eq_of_testBit_eq; intro k; cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      interval_cases a <;> interval_cases c <;> simp [Nat.add_mul_mod_self_left]
    | succ k =>
      have hac : a ^^^ c < 2 := by interval_cases a <;> interval_cases c <;> decide
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (a + 2 * b) / 2 = b by omega, show (c + 2 * d) / 2 = d by omega,
        show ((a ^^^ c) + 2 * (b ^^^ d)) / 2 = b ^^^ d by omega, Nat.testBit_xor]
  dsimp only [encodeFin6, Pi.add_apply]; rw [hbit, hbit, hbit, hbit, hbit, hbit]
  have hL : ∀ a₀ a₁ a₂ a₃ a₄ a₅ : Nat, a₀ + 2 * a₁ + 4 * a₂ + 8 * a₃ + 16 * a₄ + 32 * a₅ =
      a₀ + 2 * (a₁ + 2 * (a₂ + 2 * (a₃ + 2 * (a₄ + 2 * a₅)))) := by omega
  rw [hL, hL, hL, hstep _ _ _ _ (y 0).val_lt (z 0).val_lt,
    hstep _ _ _ _ (y 1).val_lt (z 1).val_lt, hstep _ _ _ _ (y 2).val_lt (z 2).val_lt,
    hstep _ _ _ _ (y 3).val_lt (z 3).val_lt, hstep _ _ _ _ (y 4).val_lt (z 4).val_lt]
private lemma ex55Phi_encode_eq (y : Fin 6 → ZMod 2) :
    encodeFin4 (ex55Phi y) = ex55PhiCode (encodeFin6 y) := by revert y; decide
private lemma encodeFin4_zero_iff (a : Fin 4 → ZMod 2) : encodeFin4 a = 0 ↔ a = 0 := by
  revert a; decide
private lemma encodeFin4_add (a b : Fin 4 → ZMod 2) :
    encodeFin4 (a + b) = encodeFin4 a ^^^ encodeFin4 b := by revert a b; decide
private lemma dotProduct_fin4_eq_parity (a b : Fin 4 → ZMod 2) :
    (dotProduct a b = 0) ↔ (((((encodeFin4 a &&& encodeFin4 b) % 2) +
      ((encodeFin4 a &&& encodeFin4 b) / 2 % 2) + ((encodeFin4 a &&& encodeFin4 b) / 4 % 2) +
      ((encodeFin4 a &&& encodeFin4 b) / 8 % 2)) % 2) = 0) := by revert a b; decide
private lemma finrank_span_pair_zmod2 {n : ℕ} {a b : Fin n → ZMod 2}
    (hli : LinearIndependent (ZMod 2) ![a, b]) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2))) = 2 := by
  rw [← show Submodule.span (ZMod 2) (Set.range ![a, b]) =
    Submodule.span (ZMod 2) ({a, b} : Set (Fin n → ZMod 2)) from
      congrArg _ (by ext z; simp [or_comm])]
  simpa [Fintype.card_fin] using finrank_span_eq_card hli
private def ex55SecondDerivRow (u : Nat) : Bool :=
  (List.range 64).all fun w ↦ if u == 0 || w == 0 || u == w then true
    else !(ex55WitnessList.all fun y ↦
        (ex55PhiCode ((y ^^^ w) ^^^ u) ^^^ ex55PhiCode (y ^^^ u) ^^^
          ex55PhiCode (y ^^^ w) ^^^ ex55PhiCode y) == 0) ||
      ((u == 16 || u == 32 || u == 48) && (w == 16 || w == 32 || w == 48))
private lemma ex55SecondDerivRow_true : (List.range 64).all ex55SecondDerivRow = true := by decide
private lemma ex55Phi_encode_mem_E0 (v : Fin 6 → ZMod 2)
    (hv : encodeFin6 v = 16 ∨ encodeFin6 v = 32 ∨ encodeFin6 v = 48) :
    v = ![0, 0, 0, 0, 1, 0] ∨ v = ![0, 0, 0, 0, 0, 1] ∨ v = ![0, 0, 0, 0, 1, 1] := by
  revert v hv; decide
private lemma encodeFin6_eq_zero_iff (v : Fin 6 → ZMod 2) : encodeFin6 v = 0 ↔ v = 0 := by
  revert v; decide
private lemma ex55WitnessList_lt : ∀ y ∈ ex55WitnessList, y < 64 := by decide

/-- Almost-$(P_1^*)$ characterization of `ex55Phi`: for linearly independent directions
$a, b \in \mathbb{F}_2^6$, $D_a D_b \phi = 0$ if and only if
$\langle a, b \rangle = \langle (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1) \rangle$. -/
theorem secondDeriv_ex55Phi_eq_zero_iff_span_eq {a b : Fin 6 → ZMod 2}
    (hli : LinearIndependent (ZMod 2) ![a, b]) :
    secondDeriv a b ex55Phi = 0 ↔
      Submodule.span (ZMod 2) ({a, b} : Set (Fin 6 → ZMod 2)) =
        Submodule.span (ZMod 2)
          ({![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]} : Set (Fin 6 → ZMod 2)) := by
  let E₀ : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
    Submodule.span (ZMod 2) ({![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]} : Set (Fin 6 → ZMod 2))
  refine ⟨fun hsd ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨ha0, hb0, hab⟩ := linearIndependent_pair_zmod2_iff.mp hli
    have hu0 : encodeFin6 a ≠ 0 := fun h ↦ ha0 ((encodeFin6_eq_zero_iff a).mp h)
    have hw0 : encodeFin6 b ≠ 0 := fun h ↦ hb0 ((encodeFin6_eq_zero_iff b).mp h)
    have huw : encodeFin6 a ≠ encodeFin6 b := fun h ↦ hab <| by
      rw [← decodeFin6_encodeFin6 a, ← decodeFin6_encodeFin6 b, h]
    have hcell := List.all_eq_true.mp (List.all_eq_true.mp ex55SecondDerivRow_true
      (encodeFin6 a) (List.mem_range.mpr (encodeFin6_lt a)))
      (encodeFin6 b) (List.mem_range.mpr (encodeFin6_lt b))
    have hall : (ex55WitnessList.all fun y ↦
        (ex55PhiCode ((y ^^^ encodeFin6 b) ^^^ encodeFin6 a) ^^^
          ex55PhiCode (y ^^^ encodeFin6 a) ^^^ ex55PhiCode (y ^^^ encodeFin6 b) ^^^
          ex55PhiCode y) == 0) = true := List.all_eq_true.mpr fun y hy ↦ beq_iff_eq.mpr <| by
      have h0 := (encodeFin4_zero_iff _).mpr (congrFun hsd (decodeFin6 y))
      rwa [secondDeriv_apply, encodeFin4_add, encodeFin4_add, encodeFin4_add, ex55Phi_encode_eq,
        ex55Phi_encode_eq, ex55Phi_encode_eq, ex55Phi_encode_eq, encodeFin6_add, encodeFin6_add,
        encodeFin6_add, encodeFin6_decodeFin6 ⟨y, ex55WitnessList_lt y hy⟩] at h0
    have hcond : (encodeFin6 a == 0 || encodeFin6 b == 0 || encodeFin6 a == encodeFin6 b) =
        false := by simp [hu0, hw0, huw]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcell
    have hvec_mem : ∀ v : Fin 6 → ZMod 2, (v = ![0, 0, 0, 0, 1, 0] ∨ v = ![0, 0, 0, 0, 0, 1] ∨
        v = ![0, 0, 0, 0, 1, 1]) → v ∈ E₀ := by
      rintro v (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · rw [show (![0, 0, 0, 0, 1, 1] : Fin 6 → ZMod 2) =
            ![0, 0, 0, 0, 1, 0] + ![0, 0, 0, 0, 0, 1] by decide]
        exact E₀.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have hle : Submodule.span (ZMod 2) ({a, b} : Set (Fin 6 → ZMod 2)) ≤ E₀ :=
      Submodule.span_le.mpr fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> exact hvec_mem _ (ex55Phi_encode_mem_E0 _ (by tauto))
    exact Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_pair_zmod2 hli).trans
      (finrank_span_pair_zmod2 (linearIndependent_pair_zmod2_iff.mpr (by decide))).symm)
  · have hbasis : ∀ u ∈ ({![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]} : Set (Fin 6 → ZMod 2)),
        ∀ w ∈ ({![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]} : Set (Fin 6 → ZMod 2)),
          secondDeriv u w ex55Phi = 0 := by
      rintro u (rfl | rfl) w (rfl | rfl)
      · exact secondDeriv_self _ _
      · ext y i; revert y i; decide
      · rw [secondDeriv_comm]; ext y i; revert y i; decide
      · exact secondDeriv_self _ _
    have ha : a ∈ E₀ := by
      change a ∈ Submodule.span _ _; rw [← heq]; exact Submodule.subset_span (by simp)
    have hb : b ∈ E₀ := by
      change b ∈ Submodule.span _ _; rw [← heq]; exact Submodule.subset_span (by simp)
    exact (isMSubspace_span_iff.mpr hbasis) a ha b hb
private def ex55CompDerivRow (u : Nat) : Bool :=
  if u == 0 then true else (List.range 64).all fun v ↦ if v == 0 then true
    else ex55WitnessList.any fun y ↦ let p := u &&& (ex55PhiCode (y ^^^ v) ^^^ ex55PhiCode y)
      (((p % 2) + (p / 2 % 2) + (p / 4 % 2) + (p / 8 % 2)) % 2) != 0
private lemma ex55CompDerivRow_true : (List.range 16).all ex55CompDerivRow = true := by decide

/-- Every nonzero component $a_1 \cdot D_{b_2}\phi$ ($a_1 \in \mathbb{F}_2^4 \setminus \{0\}$,
$b_2 \in \mathbb{F}_2^6 \setminus \{0\}$) of `ex55Phi` is non-vanishing. -/
theorem component_deriv_ne_zero_ex55Phi {a₁ : Fin 4 → ZMod 2} (ha₁ : a₁ ≠ 0)
    {b₂ : Fin 6 → ZMod 2} (hb₂ : b₂ ≠ 0) :
    ∃ y : Fin 6 → ZMod 2, dotProduct a₁ (firstDeriv b₂ ex55Phi y) ≠ 0 := by
  have hu0 : encodeFin4 a₁ ≠ 0 := fun h ↦ ha₁ ((encodeFin4_zero_iff a₁).mp h)
  have hv0 : encodeFin6 b₂ ≠ 0 := fun h ↦ hb₂ ((encodeFin6_eq_zero_iff b₂).mp h)
  have hrow := List.all_eq_true.mp ex55CompDerivRow_true _ (List.mem_range.mpr (encodeFin4_lt a₁))
  simp only [ex55CompDerivRow, beq_iff_eq, hu0, ↓reduceIte] at hrow
  have hcell := List.all_eq_true.mp hrow _ (List.mem_range.mpr (encodeFin6_lt b₂))
  simp only [hv0, ↓reduceIte] at hcell
  obtain ⟨y, hy_mem, hy_ok⟩ := List.any_eq_true.mp hcell
  refine ⟨decodeFin6 y, fun hdot ↦ ?_⟩; rw [dotProduct_fin4_eq_parity] at hdot
  have hd : encodeFin4 (firstDeriv b₂ ex55Phi (decodeFin6 y)) =
      ex55PhiCode (y ^^^ encodeFin6 b₂) ^^^ ex55PhiCode y := by
    rw [firstDeriv_apply, encodeFin4_add, ex55Phi_encode_eq, ex55Phi_encode_eq, encodeFin6_add,
      encodeFin6_decodeFin6 ⟨y, ex55WitnessList_lt y hy_mem⟩]
  simp only [hd, bne_iff_ne] at hdot hy_ok; exact hy_ok hdot

private lemma secondDeriv_snd_eq_zero_of_isMSubspace_mmProdForm {p q : ℕ}
    {φ : (Fin q → ZMod 2) → (Fin p → ZMod 2)} {h : (Fin q → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) ((Fin p → ZMod 2) × (Fin q → ZMod 2))}
    (hW : IsMSubspace (mmProdForm φ h) W) {a₁ b₁ : Fin p → ZMod 2} {a₂ b₂ : Fin q → ZMod 2}
    (ha : (a₁, a₂) ∈ W) (hb : (b₁, b₂) ∈ W) : secondDeriv a₂ b₂ φ = 0 := by
  ext y i
  have hxy := isMSubspace_iff_apply.mp hW (a₁, a₂) ha (b₁, b₂) hb (Pi.single i 1, y)
  have h0y := isMSubspace_iff_apply.mp hW (a₁, a₂) ha (b₁, b₂) hb (0, y)
  rw [secondDeriv_mmProdForm, dotProduct_comm (Pi.single i (1 : ZMod 2)),
    dotProduct_single, mul_one, add_assoc, add_assoc] at hxy
  rw [secondDeriv_mmProdForm, dotProduct_comm (0 : Fin p → ZMod 2), dotProduct_zero,
    zero_add, add_assoc] at h0y; simpa [h0y] using hxy
private lemma finrank_map_snd_add_finrank_comap_inl_prod {p q : ℕ}
    (W : Submodule (ZMod 2) ((Fin p → ZMod 2) × (Fin q → ZMod 2))) :
    Module.finrank (ZMod 2) (W.map (LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2))) +
      Module.finrank (ZMod 2)
        (W.comap (LinearMap.inl (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2))) =
      Module.finrank (ZMod 2) W := by
  let f₂ := (LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2)).domRestrict W
  have hrng : LinearMap.range f₂ =
      W.map (LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2)) := by ext y; simp [f₂]
  let eKer : LinearMap.ker f₂ ≃ₗ[ZMod 2]
      W.comap (LinearMap.inl (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2)) :=
    { toFun := fun u ↦ ⟨u.1.1.1, by
        change (u.1.1.1, (0 : Fin q → ZMod 2)) ∈ W; rw [← (u.2 : u.1.1.2 = 0)]; exact u.1.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨⟨(x.1, 0), x.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨_, y⟩, _⟩, hy⟩ ↦ by change y = 0 at hy; subst hy; rfl
      right_inv := fun _ ↦ rfl }
  rw [← hrng, ← eKer.finrank_eq]; exact LinearMap.finrank_range_add_finrank_ker f₂
private lemma isMSubspace_evenMMForm_iff_mmProdForm {m k : ℕ} (hk : k ≤ m)
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    IsMSubspace (evenMMForm hk φ h) V ↔
      IsMSubspace (mmProdForm φ h) (V.map (evenBlockEquiv m k hk).symm.toLinearMap) := by
  let e := evenBlockEquiv m k hk
  have he_eq : evenMMForm hk φ h = fun z ↦ mmProdForm φ h (e.symm z) := by
    ext z; rw [evenMMForm_def]
  rw [isMSubspace_iff_apply, isMSubspace_iff_apply]
  refine ⟨fun hV _ ⟨a, ha, ha_eq⟩ _ ⟨b, hb, hb_eq⟩ xy ↦ ?_, fun hW a ha b hb z ↦ ?_⟩
  · subst ha_eq; subst hb_eq; have hz := hV a ha b hb (e xy)
    rw [he_eq] at hz; simpa [secondDeriv_apply, map_add] using hz
  · have hz := hW _ (Submodule.mem_map_of_mem ha) _ (Submodule.mem_map_of_mem hb) (e.symm z)
    rw [he_eq]; simpa [secondDeriv_apply, map_add] using hz
private lemma finrank_map_snd_le_two_ex55Phi (h : (Fin 6 → ZMod 2) → ZMod 2)
    {W : Submodule (ZMod 2) ((Fin 4 → ZMod 2) × (Fin 6 → ZMod 2))}
    (hW : IsMSubspace (mmProdForm ex55Phi h) W) :
    Module.finrank (ZMod 2) (W.map (LinearMap.snd (ZMod 2) (Fin 4 → ZMod 2) (Fin 6 → ZMod 2))) ≤
      2 := by
  set pr₂ := LinearMap.snd (ZMod 2) (Fin 4 → ZMod 2) (Fin 6 → ZMod 2)
  let E₀ : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
    Submodule.span (ZMod 2) ({![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]} : Set (Fin 6 → ZMod 2))
  have hdim_E0 : Module.finrank (ZMod 2) E₀ = 2 :=
    finrank_span_pair_zmod2 (linearIndependent_pair_zmod2_iff.mpr (by decide))
  by_cases hle1 : Module.finrank (ZMod 2) (W.map pr₂) ≤ 1
  · omega
  · have hne_bot : W.map pr₂ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hle1; omega
    obtain ⟨a₂, ha₂_mem, ha₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨b₂, hb₂_mem, hb₂_not_span⟩ : ∃ b₂ ∈ W.map pr₂,
        b₂ ∉ Submodule.span (ZMod 2) ({a₂} : Set (Fin 6 → ZMod 2)) := by
      by_contra! hall; have hle := Submodule.finrank_mono hall
      rw [finrank_span_singleton ha₂_ne] at hle; omega
    have hli : LinearIndependent (ZMod 2) ![a₂, b₂] := linearIndependent_pair_zmod2_iff.mpr
      ⟨ha₂_ne, fun h0 ↦ hb₂_not_span (h0 ▸ Submodule.zero_mem _),
        fun h ↦ hb₂_not_span (h ▸ Submodule.subset_span (Set.mem_singleton a₂))⟩
    rcases ha₂_mem with ⟨⟨a₁, a₂'⟩, haW, ha₂_eq⟩; rcases hb₂_mem with ⟨⟨b₁, b₂'⟩, hbW, hb₂_eq⟩
    dsimp [pr₂] at ha₂_eq hb₂_eq; subst ha₂_eq; subst hb₂_eq
    have hspan_eq := (secondDeriv_ex55Phi_eq_zero_iff_span_eq hli).mp
      (secondDeriv_snd_eq_zero_of_isMSubspace_mmProdForm hW haW hbW)
    have hle_E0 : W.map pr₂ ≤ E₀ := fun c₂ hc₂ ↦ by
      by_cases hc0 : c₂ = 0
      · exact hc0 ▸ E₀.zero_mem
      · by_cases hca : c₂ = a₂'
        · rw [hca]; change a₂' ∈ Submodule.span _ _; rw [← hspan_eq]
          exact Submodule.subset_span (by simp)
        · rcases hc₂ with ⟨⟨c₁, c₂'⟩, hcW, hc₂_eq⟩; dsimp [pr₂] at hc₂_eq; subst hc₂_eq
          have hspan_ac := (secondDeriv_ex55Phi_eq_zero_iff_span_eq
            (linearIndependent_pair_zmod2_iff.mpr ⟨ha₂_ne, hc0, Ne.symm hca⟩)).mp
            (secondDeriv_snd_eq_zero_of_isMSubspace_mmProdForm hW haW hcW)
          change c₂' ∈ Submodule.span _ _; rw [← hspan_ac]; exact Submodule.subset_span (by simp)
    exact (Submodule.finrank_mono hle_E0).trans (le_of_eq hdim_E0)

/-- For every Boolean function $h : \mathbb{F}_2^6 \to \mathbb{F}_2$, every $\mathcal{M}$-subspace
$V \le \mathbb{F}_2^{10}$ of $f(x, y) = x \cdot \phi(y) + h(y)$ ($\phi = \mathrm{ex55Phi}$) has
dimension at most $4$, and $\mathbb{F}_2^4 \times \{0_6\}$ is the unique $4$-dimensional
$\mathcal{M}$-subspace of $f$. -/
theorem unique_maximal_mSubspace_ex55Phi (h : (Fin 6 → ZMod 2) → ZMod 2) :
    (∀ V : Submodule (ZMod 2) (Fin (2 * 5) → ZMod 2),
      IsMSubspace (almostMMForm (by decide : 1 ≤ 5) ex55Phi h) V →
        Module.finrank (ZMod 2) V ≤ 4) ∧
    (∀ V : Submodule (ZMod 2) (Fin (2 * 5) → ZMod 2), Module.finrank (ZMod 2) V = 4 →
      (IsMSubspace (almostMMForm (by decide : 1 ≤ 5) ex55Phi h) V ↔
        V = canonicalEvenMSubspace 5 1 (by decide : 1 ≤ 5))) := by
  let e := evenBlockEquiv 5 1 (by decide : 1 ≤ 5); let E := canonicalProdMSubspace 4 6
  have hmain : ∀ W : Submodule (ZMod 2) ((Fin 4 → ZMod 2) × (Fin 6 → ZMod 2)),
      IsMSubspace (mmProdForm ex55Phi h) W →
        Module.finrank (ZMod 2) W ≤ 4 ∧ (Module.finrank (ZMod 2) W = 4 → W = E) := by
    intro W hW; set pr₂ := LinearMap.snd (ZMod 2) (Fin 4 → ZMod 2) (Fin 6 → ZMod 2)
    set U := W.comap (LinearMap.inl (ZMod 2) (Fin 4 → ZMod 2) (Fin 6 → ZMod 2))
    have hrn := finrank_map_snd_add_finrank_comap_inl_prod W
    by_cases hbot : W.map pr₂ = ⊥
    · have hleE : W ≤ E := fun ⟨x, y⟩ hxy ↦ (mem_canonicalProdMSubspace_iff _ _ _).mpr <| by
        have hy : y ∈ W.map pr₂ := ⟨(x, y), hxy, rfl⟩; rwa [hbot, Submodule.mem_bot] at hy
      exact ⟨by simpa [E, finrank_canonicalProdMSubspace] using Submodule.finrank_mono hleE,
        fun hdim ↦ Submodule.eq_of_le_of_finrank_eq hleE
          (by rw [hdim, finrank_canonicalProdMSubspace])⟩
    · obtain ⟨_, ⟨⟨b₁, b₂⟩, hbW, rfl⟩, hb₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hU_bot : U = ⊥ := by
        rw [eq_bot_iff]; intro a₁ ha₁; rw [Submodule.mem_bot]; by_contra ha₁_ne
        obtain ⟨y, hy⟩ := component_deriv_ne_zero_ex55Phi ha₁_ne hb₂_ne
        have hsd := isMSubspace_iff_apply.mp hW (a₁, 0) ha₁ (b₁, b₂) hbW (0, y)
        have hfd0 : firstDeriv 0 ex55Phi (y + b₂) = 0 := by
          simp [firstDeriv_apply, add_self_zmod2]
        rw [secondDeriv_mmProdForm, dotProduct_comm (0 : Fin 4 → ZMod 2), dotProduct_zero,
          zero_add, add_zero, secondDeriv_zero_left, Pi.zero_apply, hfd0, dotProduct_zero,
          add_zero, add_zero] at hsd; exact hy hsd
      have hpr₂_le := finrank_map_snd_le_two_ex55Phi h hW
      dsimp only [U] at hU_bot; rw [hU_bot, finrank_bot, add_zero] at hrn
      exact ⟨by omega, fun _ ↦ by omega⟩
  refine ⟨fun V hV ↦ ?_, fun V hdim ↦ ?_⟩
  · rw [← LinearEquiv.finrank_map_eq e.symm V]
    exact (hmain _ ((isMSubspace_evenMMForm_iff_mmProdForm _ _ _ _).mp
      (by rwa [almostMMForm_def] at hV))).1
  · refine ⟨fun hV ↦ ?_, fun hEq ↦ hEq ▸ isMSubspace_canonical_almostMMForm _ ex55Phi h⟩
    have hW_eq : V.map e.symm.toLinearMap = E :=
      (hmain _ ((isMSubspace_evenMMForm_iff_mmProdForm _ _ _ _).mp
        (by rwa [almostMMForm_def] at hV))).2 (by rw [LinearEquiv.finrank_map_eq, hdim])
    have hmap : (V.map e.symm.toLinearMap).map e.toLinearMap =
        canonicalEvenMSubspace 5 1 (by decide : 1 ≤ 5) := by
      rw [hW_eq, canonicalEvenMSubspace_def]
    rwa [← Submodule.map_comp,
      show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by ext z; simp,
      Submodule.map_id] at hmap

/-- Whenever $h : \mathbb{F}_2^6 \to \mathbb{F}_2$ makes $f(x, y) = x \cdot \phi(y) + h(y)$
($\phi = \mathrm{ex55Phi}$) bent on $\mathbb{F}_2^{10}$, $f$ belongs to
$\mathcal{GMM}_6 \setminus \mathcal{M}^\#$, showing that property $(P_1^*)$ is sufficient but not
necessary for constructing bent functions in $\mathcal{GMM}_{m+1} \setminus \mathcal{M}^\#$. -/
theorem ex55Phi_mem_gmmClass_sdiff (h : (Fin 6 → ZMod 2) → ZMod 2)
    (hbent : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 5) ex55Phi h)) :
    almostMMForm (by decide : 1 ≤ 5) ex55Phi h ∈ gmmClass 5 1 \ mmCompletedClass 5 := by
  refine ⟨almostMMForm_mem_gmmClass (by decide : 1 ≤ 5) ex55Phi h, ?_⟩
  rw [dillon_mem_mmCompletedClass_iff hbent]; rintro ⟨U, hdim, hU⟩
  have hle := (unique_maximal_mSubspace_ex55Phi h).1 U hU; omega

/-! ### Four-Concatenated Vectorial Maps $\phi = \sigma_1 \parallel \sigma_2 \parallel \sigma_3
\parallel (\sigma_1 + \sigma_2 + \sigma_3)$ -/

private lemma exists_le_finrank_eq_loc {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (W : Submodule (ZMod 2) V) {r : ℕ}
    (hr : r ≤ Module.finrank (ZMod 2) W) :
    ∃ W' : Submodule (ZMod 2) V, W' ≤ W ∧ Module.finrank (ZMod 2) W' = r := by
  let b := Module.finBasis (ZMod 2) W
  let g : Fin r → Fin (Module.finrank (ZMod 2) W) := fun j ↦ ⟨j.val, by omega⟩
  have hli : LinearIndependent (ZMod 2) (fun j ↦ (b (g j) : V)) :=
    (W.subtype.linearIndependent_iff_of_injOn (W.injective_subtype.injOn)).mpr
      (b.linearIndependent.comp g (fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)))
  exact ⟨Submodule.span (ZMod 2) (Set.range fun j ↦ (b (g j) : V)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b _).2),
    by simpa [Fintype.card_fin] using finrank_span_eq_card hli⟩

private lemma evenFourConcatVec_equalBlockEquiv_eq_evenBlockEquiv {m : ℕ}
    (x y : Fin m → ZMod 2) (z₁ z₂ : ZMod 2) :
    evenFourConcatVec (equalBlockEquiv m (x, y)) z₁ z₂ =
      evenBlockEquiv (m + 1) 1 (Nat.le_add_left 1 m) (x, fourConcatVec y z₁ z₂) := by
  ext i; rw [evenFourConcatVec_def, evenBlockEquiv_def, equalBlockEquiv_def, evenBlockEquiv_def]
  simp only [LinearEquiv.trans_apply, finCastLinearEquiv_apply]
  rcases (by omega : i.val < m ∨ (m ≤ i.val ∧ i.val < 2 * m) ∨ i.val = 2 * m ∨ i.val = 2 * m + 1)
    with hi | ⟨ha, hb⟩ | hi | hi
  · rw [show Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) i = Fin.castAdd 2 ⟨i.val, by omega⟩
        from rfl, fourConcatVec_castAdd, finCastLinearEquiv_apply,
      show Fin.cast (by omega : 2 * m = m - 0 + (m + 0)) ⟨i.val, by omega⟩ =
        Fin.castAdd (m + 0) ⟨i.val, by omega⟩ from rfl, blockSplitEquiv_castAdd,
      show Fin.cast (by omega : 2 * (m + 1) = m + 1 - 1 + (m + 1 + 1)) i =
        Fin.castAdd (m + 1 + 1) ⟨i.val, by omega⟩ from rfl, blockSplitEquiv_castAdd]
  · rw [show Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) i = Fin.castAdd 2 ⟨i.val, by omega⟩
        from rfl, fourConcatVec_castAdd, finCastLinearEquiv_apply,
      show Fin.cast (by omega : 2 * m = m - 0 + (m + 0)) ⟨i.val, by omega⟩ =
        Fin.natAdd (m - 0) ⟨i.val - m, by omega⟩ from Fin.ext (by simp; omega),
      blockSplitEquiv_natAdd,
      show Fin.cast (by omega : 2 * (m + 1) = m + 1 - 1 + (m + 1 + 1)) i =
        Fin.natAdd (m + 1 - 1) (Fin.castAdd 2 ⟨i.val - m, by omega⟩) from
        Fin.ext (by simp; omega), blockSplitEquiv_natAdd]
    exact (fourConcatVec_castAdd y z₁ z₂ ⟨i.val - m, by omega⟩).symm
  · rw [show Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) i = Fin.natAdd (2 * m) 0 from
        Fin.ext (by simp; omega), fourConcatVec_natAdd_zero,
      show Fin.cast (by omega : 2 * (m + 1) = m + 1 - 1 + (m + 1 + 1)) i =
        Fin.natAdd (m + 1 - 1) (Fin.natAdd m (0 : Fin 2)) from Fin.ext (by simp; omega),
      blockSplitEquiv_natAdd]; exact (fourConcatVec_natAdd_zero y z₁ z₂).symm
  · rw [show Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) i = Fin.natAdd (2 * m) 1 from
        Fin.ext (by simp; omega), fourConcatVec_natAdd_one,
      show Fin.cast (by omega : 2 * (m + 1) = m + 1 - 1 + (m + 1 + 1)) i =
        Fin.natAdd (m + 1 - 1) (Fin.natAdd m (1 : Fin 2)) from Fin.ext (by simp; omega),
      blockSplitEquiv_natAdd]; exact (fourConcatVec_natAdd_one y z₁ z₂).symm

/-- Slice decomposition of $f(x, y') = x \cdot \phi(y') + h(y')$ for a four-concatenated vectorial
mapping $\phi = \sigma_1 \parallel \sigma_2 \parallel \sigma_3 \parallel \sigma_4$:
$f = f_1 \parallel f_2 \parallel f_3 \parallel f_4$ with
$f_i(x, y) = x \cdot \sigma_i(y) + h_i(y)$ on $\mathbb{F}_2^{2m}$. -/
theorem almostMMForm_vecFourConcat_eq_evenFourConcat {m : ℕ}
    (σ₁ σ₂ σ₃ σ₄ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin (m + 2) → ZMod 2) → ZMod 2) :
    almostMMForm (Nat.le_add_left 1 m) (vecFourConcat σ₁ σ₂ σ₃ σ₄) h =
      evenFourConcat (equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0)))
        (equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1)))
        (equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0)))
        (equalMMForm σ₄ (fun y ↦ h (fourConcatVec y 1 1))) := by
  funext z; obtain ⟨⟨x, y'⟩, rfl⟩ := (evenBlockEquiv (m + 1) 1 (Nat.le_add_left 1 m)).surjective z
  rw [← fourConcatVec_eta y']; generalize fourConcatHead y' = y
  generalize fourConcatBit1 y' = z₁; generalize fourConcatBit2 y' = z₂
  rw [almostMMForm_evenBlockEquiv, ← evenFourConcatVec_equalBlockEquiv_eq_evenBlockEquiv]
  rcases zmod2_eq_zero_or_one z₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one z₂ with rfl | rfl
    <;> simp [evenFourConcat_evenFourConcatVec_zero_zero,
      evenFourConcat_evenFourConcatVec_zero_one, evenFourConcat_evenFourConcatVec_one_zero,
      evenFourConcat_evenFourConcatVec_one_one, vecFourConcat_fourConcatVec_zero_zero,
      vecFourConcat_fourConcatVec_zero_one, vecFourConcat_fourConcatVec_one_zero,
      vecFourConcat_fourConcatVec_one_one, equalMMForm_equalBlockEquiv]
private lemma evenFourConcatZeroSubspace_canonicalEqualMSubspace (m : ℕ) :
    evenFourConcatZeroSubspace (canonicalEqualMSubspace m) =
      canonicalEvenMSubspace (m + 1) 1 (Nat.le_add_left 1 m) := by
  ext z; obtain ⟨⟨x, y'⟩, rfl⟩ := (evenBlockEquiv (m + 1) 1 (Nat.le_add_left 1 m)).surjective z
  rw [← fourConcatVec_eta y', ← evenFourConcatVec_equalBlockEquiv_eq_evenBlockEquiv,
    evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff,
    evenFourConcatVec_equalBlockEquiv_eq_evenBlockEquiv,
    equalBlockEquiv_mem_canonicalEqualMSubspace_iff,
    evenBlockEquiv_mem_canonicalEvenMSubspace_iff]
  exact ⟨fun ⟨hy0, h1, h2⟩ ↦ by rw [hy0, h1, h2, fourConcatVec_zero],
    fun h0 ↦ fourConcatVec_inj.mp (h0.trans fourConcatVec_zero.symm)⟩
private lemma finrank_evenFourConcatZeroSubspace_sup_single_loc {m : ℕ}
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2)
    {z₁ z₂ : ZMod 2} (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    Module.finrank (ZMod 2)
        ↥(evenFourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {evenFourConcatVec a z₁ z₂}) =
      Module.finrank (ZMod 2) V + 1 := by
  have hnot : evenFourConcatVec a z₁ z₂ ∉ evenFourConcatZeroSubspace V := by
    rw [evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff]
    rintro ⟨_, rfl, rfl⟩; rcases hz with h1 | h2 <;> [exact h1 rfl; exact h2 rfl]
  have hinf : evenFourConcatZeroSubspace V ⊓
      Submodule.span (ZMod 2) {evenFourConcatVec a z₁ z₂} = ⊥ := by
    rw [eq_bot_iff]; intro u ⟨huV, huS⟩; rcases Submodule.mem_span_singleton.mp huS with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · exact False.elim (hnot (by simpa using huV))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (evenFourConcatZeroSubspace V)
    (Submodule.span (ZMod 2) {evenFourConcatVec a z₁ z₂})
  have hne0 : evenFourConcatVec a z₁ z₂ ≠ 0 :=
    fun h ↦ hnot (h ▸ (evenFourConcatZeroSubspace V).zero_mem)
  rwa [hinf, finrank_bot, add_zero, finrank_evenFourConcatZeroSubspace,
    finrank_span_singleton hne0] at hsum
private lemma firstDeriv_equalMMForm_pair_zero_left {m : ℕ}
    (σᵢ σⱼ : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (hᵢ hⱼ : (Fin m → ZMod 2) → ZMod 2)
    (v₁ a₁ a₂ x y : Fin m → ZMod 2) :
    (firstDeriv (equalBlockEquiv m (v₁, 0)) (equalMMForm σᵢ hᵢ) +
      firstDeriv (equalBlockEquiv m (v₁, 0))
        (translateMap (equalBlockEquiv m (a₁, a₂)) (equalMMForm σⱼ hⱼ)))
      (equalBlockEquiv m (x, y)) = dotProduct v₁ (σᵢ y + σⱼ (y + a₂)) := by
  simp only [Pi.add_apply, firstDeriv_apply, translateMap_apply, ← map_add, Prod.mk_add_mk,
    equalMMForm_equalBlockEquiv, add_zero, add_dotProduct, dotProduct_add]
  calc _ = (x ⬝ᵥ σᵢ y + x ⬝ᵥ σᵢ y) + (hᵢ y + hᵢ y) + (x ⬝ᵥ σⱼ (y + a₂) + x ⬝ᵥ σⱼ (y + a₂)) +
        (a₁ ⬝ᵥ σⱼ (y + a₂) + a₁ ⬝ᵥ σⱼ (y + a₂)) + (hⱼ (y + a₂) + hⱼ (y + a₂)) +
        (v₁ ⬝ᵥ σᵢ y + v₁ ⬝ᵥ σⱼ (y + a₂)) := by abel
    _ = _ := by simp only [add_self_zmod2, zero_add]
private lemma exists_mem_canonicalEqualMSubspace_firstDeriv_pair_ne_zero {m : ℕ}
    {σᵢ σⱼ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hᵢ hⱼ : (Fin m → ZMod 2) → ZMod 2)
    (a : Fin (2 * m) → ZMod 2) (hne : ∀ u : Fin m → ZMod 2, σᵢ ≠ translateMap u σⱼ) :
    ∃ v ∈ canonicalEqualMSubspace m, firstDeriv v (equalMMForm σᵢ hᵢ) +
      firstDeriv v (translateMap a (equalMMForm σⱼ hⱼ)) ≠ 0 := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (equalBlockEquiv m).surjective a
  obtain ⟨y, hy⟩ : ∃ y, σᵢ y ≠ σⱼ (y + a₂) := by by_contra! hall; exact hne a₂ (funext hall)
  obtain ⟨i, hi⟩ : ∃ i, σᵢ y i ≠ σⱼ (y + a₂) i := by by_contra! hall; exact hy (funext hall)
  refine ⟨equalBlockEquiv m (Pi.single i 1, 0),
    (equalBlockEquiv_mem_canonicalEqualMSubspace_iff m _ _).mpr rfl, fun hzero ↦ ?_⟩
  have hev := congrFun hzero (equalBlockEquiv m (0, y))
  rw [firstDeriv_equalMMForm_pair_zero_left, Pi.zero_apply, dotProduct_comm, dotProduct_single,
    mul_one, Pi.add_apply] at hev; exact hi (eq_of_add_eq_zero_zmod2 hev)
private lemma firstDeriv_equalMMForm_pair_ne_zero_of_deg_one {m : ℕ}
    {σ₁ σ₂ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (h₁ h₂ : (Fin m → ZMod 2) → ZMod 2)
    (hbij : Function.Bijective (σ₁ + σ₂)) (hdeg : vecAlgDeg σ₂ = 1)
    {v : Fin (2 * m) → ZMod 2} (hv : v ≠ 0) (b : Fin (2 * m) → ZMod 2) :
    firstDeriv v (equalMMForm σ₁ h₁) + firstDeriv v (translateMap b (equalMMForm σ₂ h₂)) ≠ 0 := by
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (equalBlockEquiv m).surjective v
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (equalBlockEquiv m).surjective b
  obtain ⟨L, _, hσ₂⟩ := (vecAlgDeg_eq_one_iff_exists_ne_zero_linearMap σ₂).mp hdeg; intro hzero
  by_cases hv₂ : v₂ = 0
  · subst hv₂; have hv₁ : v₁ ≠ 0 := fun h ↦ hv (by simp [h])
    have hshift_bij : Function.Bijective (fun y ↦ σ₁ y + σ₂ (y + b₂)) := by
      rw [show (fun y ↦ σ₁ y + σ₂ (y + b₂)) = (fun w ↦ w + L b₂) ∘ (σ₁ + σ₂) from
        funext fun y ↦ by
          simp only [Function.comp_apply, Pi.add_apply]; rw [hσ₂ (y + b₂), hσ₂ y, map_add]; abel]
      exact (Equiv.addRight (L b₂)).bijective.comp hbij
    have hbal := isBalancedZMod2_dotProduct_of_bijective hshift_bij hv₁
    have hconst0 : (fun y ↦ dotProduct v₁ (σ₁ y + σ₂ (y + b₂))) = 0 := funext fun y ↦ by
      have hev := congrFun hzero (equalBlockEquiv m (0, y))
      rwa [firstDeriv_equalMMForm_pair_zero_left, Pi.zero_apply] at hev
    rw [hconst0, isBalancedZMod2_iff_walshHadamardInt_zero_eq_zero, walshHadamardInt_def] at hbal
    have hcard_pos : (0 : ℤ) < (Fintype.card (Fin m → ZMod 2) : ℤ) := by positivity
    simp only [Pi.zero_apply, zero_dotProduct, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hbal; rw [show zmod2SignInt 0 = 1 by decide, mul_one] at hbal; omega
  · have hlin : ∀ x y : Fin m → ZMod 2, dotProduct x (firstDeriv v₂ (σ₁ + σ₂) y) = 0 :=
        fun x y ↦ by
      have hdiff := congrArg₂ (· + ·) (congrFun hzero (equalBlockEquiv m (x, y)))
        (congrFun hzero (equalBlockEquiv m (0, y)))
      simp only [Pi.zero_apply, add_zero, Pi.add_apply, firstDeriv_apply, translateMap_apply,
        ← map_add, Prod.mk_add_mk, equalMMForm_equalBlockEquiv, zero_add] at hdiff
      have hσ₂_diff : σ₂ (y + b₂ + v₂) + σ₂ (y + b₂) = L v₂ := by
        rw [hσ₂ (y + b₂ + v₂), hσ₂ (y + b₂), map_add]
        calc _ = (L (y + b₂) + L (y + b₂)) + (σ₂ 0 + σ₂ 0) + L v₂ := by abel
          _ = L v₂ := by simp only [add_self_zmod2, zero_add]
      have hσ₂_y : σ₂ (y + v₂) + σ₂ y = L v₂ := by
        rw [hσ₂ (y + v₂), hσ₂ y, map_add]
        calc _ = (L y + L y) + (σ₂ 0 + σ₂ 0) + L v₂ := by abel
          _ = L v₂ := by simp only [add_self_zmod2, zero_add]
      rw [show y + v₂ + b₂ = y + b₂ + v₂ by abel] at hdiff
      simp only [add_dotProduct, zero_dotProduct, zero_add] at hdiff
      have hsum :
          (x ⬝ᵥ σ₁ (y + v₂) + v₁ ⬝ᵥ σ₁ (y + v₂) + h₁ (y + v₂) + (x ⬝ᵥ σ₁ y + h₁ y) +
            (x ⬝ᵥ σ₂ (y + b₂ + v₂) + v₁ ⬝ᵥ σ₂ (y + b₂ + v₂) + b₁ ⬝ᵥ σ₂ (y + b₂ + v₂) +
              h₂ (y + b₂ + v₂) + (x ⬝ᵥ σ₂ (y + b₂) + b₁ ⬝ᵥ σ₂ (y + b₂) + h₂ (y + b₂)))) +
          (v₁ ⬝ᵥ σ₁ (y + v₂) + h₁ (y + v₂) + h₁ y +
            (v₁ ⬝ᵥ σ₂ (y + b₂ + v₂) + b₁ ⬝ᵥ σ₂ (y + b₂ + v₂) + h₂ (y + b₂ + v₂) +
              (b₁ ⬝ᵥ σ₂ (y + b₂) + h₂ (y + b₂)))) =
          x ⬝ᵥ (σ₁ (y + v₂) + σ₁ y + (σ₂ (y + b₂ + v₂) + σ₂ (y + b₂))) := by
        rw [dotProduct_add, dotProduct_add, dotProduct_add]
        calc _ = (v₁ ⬝ᵥ σ₁ (y + v₂) + v₁ ⬝ᵥ σ₁ (y + v₂)) + (h₁ (y + v₂) + h₁ (y + v₂)) +
              (h₁ y + h₁ y) + (b₁ ⬝ᵥ σ₂ (y + b₂ + v₂) + b₁ ⬝ᵥ σ₂ (y + b₂ + v₂)) +
              (v₁ ⬝ᵥ σ₂ (y + b₂ + v₂) + v₁ ⬝ᵥ σ₂ (y + b₂ + v₂)) +
              (h₂ (y + b₂ + v₂) + h₂ (y + b₂ + v₂)) +
              (b₁ ⬝ᵥ σ₂ (y + b₂) + b₁ ⬝ᵥ σ₂ (y + b₂)) + (h₂ (y + b₂) + h₂ (y + b₂)) +
              (x ⬝ᵥ σ₁ (y + v₂) + x ⬝ᵥ σ₁ y + (x ⬝ᵥ σ₂ (y + b₂ + v₂) + x ⬝ᵥ σ₂ (y + b₂))) := by
                abel
          _ = _ := by simp only [add_self_zmod2, zero_add]
      rw [hsum, hσ₂_diff, ← hσ₂_y] at hdiff
      rwa [show firstDeriv v₂ (σ₁ + σ₂) y = σ₁ (y + v₂) + σ₁ y + (σ₂ (y + v₂) + σ₂ y) by
        simp only [firstDeriv_apply, Pi.add_apply]; abel]
    exact not_firstDeriv_eq_zero_of_bijective hbij hv₂ <| by
      ext y i; simpa [dotProduct_comm, dotProduct_single] using hlin (Pi.single i 1) y

/-- Valid core of the four-concatenated vectorial construction: for $m \ge 1$ and
$\phi = \sigma_1 \parallel \sigma_2 \parallel \sigma_3 \parallel (\sigma_1 + \sigma_2 + \sigma_3)$
satisfying hypotheses (a), (b), and (c) on the slices $f_i(x, y) = x \cdot \sigma_i(y) + h_i(y)$,
the canonical $m$-dimensional subspace $\mathbb{F}_2^m \times \{0_{m+2}\}$ is an
$\mathcal{M}$-subspace of $f(x, y') = x \cdot \phi(y') + h(y')$, every $\mathcal{M}$-subspace of
$f$ has dimension at most $m$, and if $f$ is bent then $f \notin \mathcal{M}^\#$. -/
theorem thm56_finrank_le_and_not_mem_mmCompletedClass {m : ℕ} (hm : 1 ≤ m)
    {σ₁ σ₂ σ₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (h : (Fin (m + 2) → ZMod 2) → ZMod 2)
    (ha_max : ∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsMSubspace (equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))) V →
      IsMSubspace (equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))) V →
      IsMSubspace (equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))) V →
      IsMSubspace (equalMMForm (σ₁ + σ₂ + σ₃) (fun y ↦ h (fourConcatVec y 1 1))) V →
        Module.finrank (ZMod 2) V ≤ m)
    (ha_uniq : ∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2), Module.finrank (ZMod 2) V = m →
      ((IsMSubspace (equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))) V ∧
        IsMSubspace (equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))) V ∧
        IsMSubspace (equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))) V ∧
        IsMSubspace (equalMMForm (σ₁ + σ₂ + σ₃) (fun y ↦ h (fourConcatVec y 1 1))) V) ↔
          V = canonicalEqualMSubspace m))
    (hb : Function.Bijective (σ₁ + σ₂) ∧ vecAlgDeg σ₂ = 1)
    (hc : ∀ u : Fin m → ZMod 2,
      σ₁ ≠ translateMap u σ₂ ∧ σ₁ ≠ translateMap u σ₃ ∧ σ₂ ≠ translateMap u σ₃) :
    let f := almostMMForm (Nat.le_add_left 1 m) (vecFourConcat σ₁ σ₂ σ₃ (σ₁ + σ₂ + σ₃)) h
    IsMSubspace f (canonicalEvenMSubspace (m + 1) 1 (Nat.le_add_left 1 m)) ∧
      (∀ W : Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2),
        IsMSubspace f W → Module.finrank (ZMod 2) W ≤ m) ∧
      (IsBentZMod2 f → f ∉ mmCompletedClass (m + 1)) := by
  let σ₄ := σ₁ + σ₂ + σ₃; let f₁ := equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))
  let f₂ := equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))
  let f₃ := equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))
  let f₄ := equalMMForm σ₄ (fun y ↦ h (fourConcatVec y 1 1))
  let f := almostMMForm (Nat.le_add_left 1 m) (vecFourConcat σ₁ σ₂ σ₃ σ₄) h
  have hf_eq := almostMMForm_vecFourConcat_eq_evenFourConcat σ₁ σ₂ σ₃ σ₄ h
  have hle : ∀ W : Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2),
      IsMSubspace f W → Module.finrank (ZMod 2) W ≤ m := by
    intro W hW; by_contra hgt
    obtain ⟨W', hW'_le, hW'_dim⟩ := exists_le_finrank_eq_loc W (show m + 1 ≤ _ by omega)
    have hW'_M : IsMSubspace (evenFourConcat f₁ f₂ f₃ f₄) W' := hf_eq ▸ hW.mono hW'_le
    rcases (isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff (k := m - 1)
        (show Module.finrank (ZMod 2) W' = (m - 1) + 2 by omega)).mp hW'_M with
      ⟨V, hVdim, h1, h2, h3, h4, _⟩ | ⟨V, a, hVdim, h1, h2, h3, h4, hv, _⟩ |
      ⟨V, a, hVdim, h1, h2, h3, h4, hv, _⟩ | ⟨V, a, hVdim, h1, h2, h3, h4, hv, _⟩ |
      ⟨V, a, b, hVdim, h1, h2, h3, h4, hv, _, _⟩
    · have := ha_max V h1 h2 h3 h4; omega
    · obtain ⟨v, hv_mem, hv_ne⟩ :=
        exists_mem_canonicalEqualMSubspace_firstDeriv_pair_ne_zero _ _ a (fun u ↦ (hc u).1)
      exact hv_ne (hv v (((ha_uniq V (by omega)).mp ⟨h1, h2, h3, h4⟩).symm ▸ hv_mem)).1
    · obtain ⟨v, hv_mem, hv_ne⟩ :=
        exists_mem_canonicalEqualMSubspace_firstDeriv_pair_ne_zero _ _ a (fun u ↦ (hc u).2.1)
      exact hv_ne (hv v (((ha_uniq V (by omega)).mp ⟨h1, h2, h3, h4⟩).symm ▸ hv_mem)).1
    · obtain ⟨v, hv_mem, hv_ne⟩ :=
        exists_mem_canonicalEqualMSubspace_firstDeriv_pair_ne_zero _ _ a (fun u ↦ (hc u).2.2)
      exact hv_ne (hv v (((ha_uniq V (by omega)).mp ⟨h1, h2, h3, h4⟩).symm ▸ hv_mem)).2
    · by_cases hm1 : m = 1
      · subst hm1
        let V₁ : Submodule (ZMod 2) (Fin (2 * 1) → ZMod 2) :=
          Submodule.span (ZMod 2) {equalBlockEquiv 1 (0, ![1])}
        have hdim1 : Module.finrank (ZMod 2) V₁ = 1 := finrank_span_singleton fun h0 ↦
          one_ne_zero (congrFun (Prod.mk.inj ((equalBlockEquiv 1).injective
            (h0.trans (map_zero _).symm))).2 0)
        have hM1 : ∀ g : (Fin (2 * 1) → ZMod 2) → ZMod 2, IsMSubspace g V₁ :=
          fun g ↦ isMSubspace_of_finrank_le_one g V₁ (by rw [hdim1])
        have hmem : equalBlockEquiv 1 (0, ![1]) ∈ canonicalEqualMSubspace 1 :=
          ((ha_uniq V₁ hdim1).mp ⟨hM1 f₁, hM1 f₂, hM1 f₃, hM1 f₄⟩) ▸ Submodule.subset_span rfl
        rw [equalBlockEquiv_mem_canonicalEqualMSubspace_iff] at hmem
        exact one_ne_zero (congrFun hmem 0)
      · have hneV : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hVdim; omega
        obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneV
        exact firstDeriv_equalMMForm_pair_ne_zero_of_deg_one _ _ hb.1 hb.2 hv0 b (hv v hvV).2.2.1
  refine ⟨isMSubspace_canonical_almostMMForm (Nat.le_add_left 1 m) _ h, hle, fun hbent ↦ ?_⟩
  rw [dillon_mem_mmCompletedClass_iff hbent]; rintro ⟨U, hdim, hU⟩; have := hle U hU; omega

private def err56S1 (y : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![y 0 + y 1 + y 2 + y 1 * y 2, y 0 * y 1 + y 2, y 1 + y 2 + y 0 * y 2]
private def err56S2 (y : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := ![0, y 1, y 2]
private def err56S3 (y : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := err56S1 y + ![1, 0, 0]

/-- Explicit counterexample on $\mathbb{F}_2^3$ ($m = 3$) refuting the intermediate uniqueness
assertion of the four-concatenated vectorial construction: $\phi = \sigma_1 \parallel \sigma_2
\parallel \sigma_3 \parallel (\sigma_1 + \sigma_2 + \sigma_3)$ with $h = 0$ satisfies $4$-to-$1$
regularity together with hypotheses (a), (b), and (c), yet $f(x, y') = x \cdot \phi(y')$ admits a
$3$-dimensional $\mathcal{M}$-subspace distinct from $\mathbb{F}_2^3 \times \{0_5\}$. -/
theorem erratum_thm56_uniqueness_false_m_eq_three :
    ∃ (σ₁ σ₂ σ₃ : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)) (h : (Fin 5 → ZMod 2) → ZMod 2),
      let σ₄ := σ₁ + σ₂ + σ₃
      let f₁ := equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))
      let f₂ := equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))
      let f₃ := equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))
      let f₄ := equalMMForm σ₄ (fun y ↦ h (fourConcatVec y 1 1))
      let f := almostMMForm (Nat.le_add_left 1 3) (vecFourConcat σ₁ σ₂ σ₃ σ₄) h
      IsRegularFiber 4 (vecFourConcat σ₁ σ₂ σ₃ σ₄) ∧
      (∀ V : Submodule (ZMod 2) (Fin (2 * 3) → ZMod 2),
        IsMSubspace f₁ V → IsMSubspace f₂ V → IsMSubspace f₃ V → IsMSubspace f₄ V →
          Module.finrank (ZMod 2) V ≤ 3) ∧
      (∀ V : Submodule (ZMod 2) (Fin (2 * 3) → ZMod 2), Module.finrank (ZMod 2) V = 3 →
        ((IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V) ↔
          V = canonicalEqualMSubspace 3)) ∧
      (Function.Bijective (σ₁ + σ₂) ∧ vecAlgDeg σ₂ = 1) ∧
      (∀ u : Fin 3 → ZMod 2,
        σ₁ ≠ translateMap u σ₂ ∧ σ₁ ≠ translateMap u σ₃ ∧ σ₂ ≠ translateMap u σ₃) ∧
      ∃ W' : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2), Module.finrank (ZMod 2) W' = 3 ∧
        IsMSubspace f W' ∧ W' ≠ canonicalEvenMSubspace 4 1 (Nat.le_add_left 1 3) := by
  refine ⟨err56S1, err56S2, err56S3, 0, ?_⟩; dsimp only
  have hS1_bij : Function.Bijective err56S1 := (Finite.injective_iff_bijective).mp (by decide)
  have hS12_bij : Function.Bijective (err56S1 + err56S2) :=
    (Finite.injective_iff_bijective).mp (by decide)
  have hS1_P1 : HasPropP1 err56S1 := by
    rw [hasPropP1_iff_forall_ne]; intro a b ha hb hab hsd
    obtain ⟨y, hy⟩ := (by decide : ∀ u w : Fin 3 → ZMod 2, u ≠ 0 → w ≠ 0 → u ≠ w →
      ∃ y : Fin 3 → ZMod 2, secondDeriv u w err56S1 y ≠ 0) a b ha hb hab
    exact hy (congrFun hsd y)
  have hS2_deg : vecAlgDeg err56S2 = 1 := by
    rw [vecAlgDeg_eq_one_iff_exists_ne_zero_linearMap]
    refine ⟨{ toFun := err56S2
              map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [err56S2]
              map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [err56S2] },
      fun hL ↦ by have h1 := congrFun (congrArg (· ![0, 1, 0]) hL) 1; simp [err56S2] at h1,
      fun y ↦ by simp [err56S2]⟩
  have hreg : IsRegularFiber 4
      (vecFourConcat err56S1 err56S2 err56S3 (err56S1 + err56S2 + err56S3)) := by
    rw [isRegularFiber_iff_card_fiberFinset]; simp only [fiberFinset_def]; decide
  have ha_max : ∀ V : Submodule (ZMod 2) (Fin (2 * 3) → ZMod 2),
      IsMSubspace (equalMMForm err56S1 0) V → IsMSubspace (equalMMForm err56S2 0) V →
      IsMSubspace (equalMMForm err56S3 0) V →
      IsMSubspace (equalMMForm (err56S1 + err56S2 + err56S3) 0) V →
        Module.finrank (ZMod 2) V ≤ 3 := fun V h1 _ _ _ ↦
    finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm (k := 0) (by decide) (by decide)
      hS1_P1 0 h1
  have ha_uniq : ∀ V : Submodule (ZMod 2) (Fin (2 * 3) → ZMod 2), Module.finrank (ZMod 2) V = 3 →
      ((IsMSubspace (equalMMForm err56S1 0) V ∧ IsMSubspace (equalMMForm err56S2 0) V ∧
        IsMSubspace (equalMMForm err56S3 0) V ∧
        IsMSubspace (equalMMForm (err56S1 + err56S2 + err56S3) 0) V) ↔
          V = canonicalEqualMSubspace 3) := fun V hdim ↦
    ⟨fun ⟨h1, _, _, _⟩ ↦ ((unique_mSubspace_and_noLinearStructures_of_hasPropP1
      (by decide : 2 ≤ 3) hS1_bij hS1_P1 0).2 V hdim).mp h1, fun hEq ↦ hEq ▸
        ⟨isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
          isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
          isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
          isMSubspace_canonicalEqualMSubspace_equalMMForm _ _⟩⟩
  have hc : ∀ u : Fin 3 → ZMod 2,
      err56S1 ≠ translateMap u err56S2 ∧ err56S1 ≠ translateMap u err56S3 ∧
        err56S2 ≠ translateMap u err56S3 := by
    intro u; obtain ⟨⟨y1, h1⟩, ⟨y2, h2⟩, ⟨y3, h3⟩⟩ := (by decide : ∀ u : Fin 3 → ZMod 2,
      (∃ y, err56S1 y ≠ err56S2 (y + u)) ∧ (∃ y, err56S1 y ≠ err56S3 (y + u)) ∧
        (∃ y, err56S2 y ≠ err56S3 (y + u))) u
    exact ⟨fun e ↦ h1 (congrFun e y1), fun e ↦ h2 (congrFun e y2), fun e ↦ h3 (congrFun e y3)⟩
  let u₁ := equalBlockEquiv 3 (![0, 1, 0], 0); let u₂ := equalBlockEquiv 3 (![0, 0, 1], 0)
  let V' := Submodule.span (ZMod 2) {u₁, u₂}
  let W' := evenFourConcatZeroSubspace V' ⊔ Submodule.span (ZMod 2) {evenFourConcatVec 0 1 0}
  have hV'_le : V' ≤ canonicalEqualMSubspace 3 := Submodule.span_le.mpr fun z hz ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl <;>
      exact (equalBlockEquiv_mem_canonicalEqualMSubspace_iff 3 _ _).mpr rfl
  have hliV' : LinearIndependent (ZMod 2) ![u₁, u₂] := linearIndependent_pair_zmod2_iff.mpr
    ⟨fun h ↦ one_ne_zero (congrFun (Prod.mk.inj ((equalBlockEquiv 3).injective
        (h.trans (map_zero _).symm))).1 1),
     fun h ↦ one_ne_zero (congrFun (Prod.mk.inj ((equalBlockEquiv 3).injective
        (h.trans (map_zero _).symm))).1 2),
     fun h ↦ one_ne_zero (congrFun (Prod.mk.inj ((equalBlockEquiv 3).injective h)).1 1)⟩
  have hM_V' : ∀ σ, IsMSubspace (equalMMForm σ 0) V' :=
    fun σ ↦ (isMSubspace_canonicalEqualMSubspace_equalMMForm σ 0).mono hV'_le
  have hv_pair : ∀ v ∈ V',
      firstDeriv v (equalMMForm err56S1 0) +
          firstDeriv v (translateMap 0 (equalMMForm err56S3 0)) = 0 ∧
      firstDeriv v (equalMMForm err56S2 0) +
          firstDeriv v (translateMap 0 (equalMMForm (err56S1 + err56S2 + err56S3) 0)) = 0 := by
    intro v hv; rcases Submodule.mem_span_pair.mp hv with ⟨c₁, c₂, rfl⟩
    let v₁ : Fin 3 → ZMod 2 := c₁ • ![0, 1, 0] + c₂ • ![0, 0, 1]
    have hv_eq : c₁ • u₁ + c₂ • u₂ = equalBlockEquiv 3 (v₁, 0) := by
      dsimp only [u₁, u₂, v₁]; rw [← map_smul, ← map_smul, ← map_add]; simp
    have hdot_e0 : dotProduct v₁ ![1, 0, 0] = 0 := by simp [v₁, dotProduct, Fin.sum_univ_three]
    rw [hv_eq, show (0 : Fin (2 * 3) → ZMod 2) = equalBlockEquiv 3 (0, 0) from (map_zero _).symm]
    refine ⟨funext fun z ↦ ?_, funext fun z ↦ ?_⟩
    · obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv 3).surjective z
      rw [firstDeriv_equalMMForm_pair_zero_left, add_zero, Pi.zero_apply,
        show err56S1 y + err56S3 y = ![1, 0, 0] by simp [err56S3, ← add_assoc, add_self_zmod2],
        hdot_e0]
    · obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv 3).surjective z
      rw [firstDeriv_equalMMForm_pair_zero_left, add_zero, Pi.zero_apply,
        show err56S2 y + (err56S1 + err56S2 + err56S3) y = ![1, 0, 0] by
          simp only [Pi.add_apply, err56S3]
          calc _ = (err56S2 y + err56S2 y) + (err56S1 y + err56S1 y) + ![1, 0, 0] := by abel
            _ = _ := by rw [add_self_zmod2, add_self_zmod2, zero_add, zero_add], hdot_e0]
  refine ⟨hreg, ha_max, ha_uniq, ⟨hS12_bij, hS2_deg⟩, hc, W',
    by rw [finrank_evenFourConcatZeroSubspace_sup_single_loc V' 0 (Or.inl one_ne_zero),
      finrank_span_pair_zmod2 hliV'], ?_, fun hW_eq ↦ ?_⟩
  · rw [almostMMForm_vecFourConcat_eq_evenFourConcat]
    exact isMSubspace_evenFourConcat_iff.mpr (Or.inr (Or.inr (Or.inl
      ⟨V', 0, hM_V' _, hM_V' _, hM_V' _, hM_V' _, hv_pair, rfl⟩)))
  · have hmem : evenFourConcatVec 0 1 0 ∈ canonicalEvenMSubspace 4 1 (Nat.le_add_left 1 3) :=
      hW_eq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [← evenFourConcatZeroSubspace_canonicalEqualMSubspace 3,
      evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff] at hmem; exact one_ne_zero hmem.2.1

/-- Exact repaired uniqueness characterization for the four-concatenated vectorial construction
($m \ge 2$): under hypotheses (a), (b), and (c), $\mathbb{F}_2^m \times \{0_{m+2}\}$ is the unique
$m$-dimensional $\mathcal{M}$-subspace of $f(x, y') = x \cdot \phi(y') + h(y')$ if and only if
no common $(m - 1)$-dimensional $\mathcal{M}$-subspace of $f_1, \dots, f_4$ admits a $1$-bit
extension (and, when $m = 2$, no $0$-dimensional $2$-bit extension satisfies
$f_1(x) + f_2(x + b) + f_3(x + a) + f_4(x + a + b) = 0$). -/
theorem thm56_unique_maximal_mSubspace_iff {m : ℕ} (hm : 2 ≤ m)
    {σ₁ σ₂ σ₃ : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (h : (Fin (m + 2) → ZMod 2) → ZMod 2)
    (ha_uniq : ∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2), Module.finrank (ZMod 2) V = m →
      ((IsMSubspace (equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))) V ∧
        IsMSubspace (equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))) V ∧
        IsMSubspace (equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))) V ∧
        IsMSubspace (equalMMForm (σ₁ + σ₂ + σ₃) (fun y ↦ h (fourConcatVec y 1 1))) V) ↔
          V = canonicalEqualMSubspace m))
    (hb : Function.Bijective (σ₁ + σ₂) ∧ vecAlgDeg σ₂ = 1) :
    let σ₄ := σ₁ + σ₂ + σ₃
    let f₁ := equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))
    let f₂ := equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))
    let f₃ := equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))
    let f₄ := equalMMForm σ₄ (fun y ↦ h (fourConcatVec y 1 1))
    let f := almostMMForm (Nat.le_add_left 1 m) (vecFourConcat σ₁ σ₂ σ₃ σ₄) h
    (∀ W : Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2), Module.finrank (ZMod 2) W = m →
      (IsMSubspace f W ↔ W = canonicalEvenMSubspace (m + 1) 1 (Nat.le_add_left 1 m))) ↔
      (¬ ∃ (V' : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V' = m - 1 ∧
        IsMSubspace f₁ V' ∧ IsMSubspace f₂ V' ∧ IsMSubspace f₃ V' ∧ IsMSubspace f₄ V' ∧
        ((∀ v ∈ V', firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
            firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∨
          (∀ v ∈ V', firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
            firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0) ∨
          (∀ v ∈ V', firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
            firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0))) ∧
      (m = 2 → ¬ ∃ a b : Fin (2 * m) → ZMod 2, ∀ x : Fin (2 * m) → ZMod 2,
        f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) := by
  dsimp only
  let σ₄ := σ₁ + σ₂ + σ₃; let f₁ := equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))
  let f₂ := equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))
  let f₃ := equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))
  let f₄ := equalMMForm σ₄ (fun y ↦ h (fourConcatVec y 1 1))
  have hf_eq := almostMMForm_vecFourConcat_eq_evenFourConcat σ₁ σ₂ σ₃ σ₄ h
  have hnot_eq : ∀ (V' : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2)
      (z₁ z₂ : ZMod 2), (z₁ ≠ 0 ∨ z₂ ≠ 0) →
      evenFourConcatZeroSubspace V' ⊔ Submodule.span (ZMod 2) {evenFourConcatVec a z₁ z₂} ≠
        canonicalEvenMSubspace (m + 1) 1 (Nat.le_add_left 1 m) := fun V' a z₁ z₂ hz hEq ↦ by
    have hmem : evenFourConcatVec a z₁ z₂ ∈ canonicalEvenMSubspace (m + 1) 1 _ :=
      hEq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [← evenFourConcatZeroSubspace_canonicalEqualMSubspace m,
      evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff] at hmem
    rcases hz with h1 | h2 <;> [exact h1 hmem.2.1; exact h2 hmem.2.2]
  constructor
  · intro huniq; refine ⟨?_, ?_⟩
    · rintro ⟨V', a, hdimV', h1, h2, h3, h4, hp | hp | hp⟩
      · exact hnot_eq V' a 0 1 (Or.inr one_ne_zero) ((huniq _ (by
          rw [finrank_evenFourConcatZeroSubspace_sup_single_loc V' a (Or.inr one_ne_zero),
            hdimV']; omega)).mp (hf_eq.symm ▸
            isMSubspace_evenFourConcat_iff.mpr
              (Or.inr (Or.inl ⟨V', a, h1, h2, h3, h4, hp, rfl⟩))))
      · exact hnot_eq V' a 1 0 (Or.inl one_ne_zero) ((huniq _ (by
          rw [finrank_evenFourConcatZeroSubspace_sup_single_loc V' a (Or.inl one_ne_zero),
            hdimV']; omega)).mp (hf_eq.symm ▸ isMSubspace_evenFourConcat_iff.mpr
              (Or.inr (Or.inr (Or.inl ⟨V', a, h1, h2, h3, h4, hp, rfl⟩)))))
      · exact hnot_eq V' a 1 1 (Or.inl one_ne_zero) ((huniq _ (by
          rw [finrank_evenFourConcatZeroSubspace_sup_single_loc V' a (Or.inl one_ne_zero),
            hdimV']; omega)).mp (hf_eq.symm ▸ isMSubspace_evenFourConcat_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨V', a, h1, h2, h3, h4, hp, rfl⟩))))))
    · rintro hm2 ⟨a, b, hab⟩
      let W := evenFourConcatZeroSubspace (⊥ : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) ⊔
        Submodule.span (ZMod 2) {evenFourConcatVec a 1 0, evenFourConcatVec b 0 1}
      have hli : LinearIndependent (ZMod 2) ![evenFourConcatVec a 1 0, evenFourConcatVec b 0 1] :=
        linearIndependent_pair_zmod2_iff.mpr
          ⟨fun h ↦ one_ne_zero
            (evenFourConcatVec_inj.mp (h.trans evenFourConcatVec_zero.symm)).2.1,
           fun h ↦ one_ne_zero
            (evenFourConcatVec_inj.mp (h.trans evenFourConcatVec_zero.symm)).2.2,
           fun h ↦ one_ne_zero (evenFourConcatVec_inj.mp h).2.1⟩
      have hdimW : Module.finrank (ZMod 2) W = m := by
        rw [show W = Submodule.span (ZMod 2) {evenFourConcatVec a 1 0, evenFourConcatVec b 0 1} by
          simp [W, evenFourConcatZeroSubspace_def], finrank_span_pair_zmod2 hli, hm2]
      have hMW : IsMSubspace (evenFourConcat f₁ f₂ f₃ f₄) W := isMSubspace_evenFourConcat_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨⊥, a, b, isMSubspace_bot _, isMSubspace_bot _,
          isMSubspace_bot _, isMSubspace_bot _, fun v hv ↦ by
            rw [Submodule.mem_bot] at hv; subst hv; simp [add_self_zmod2], hab, rfl⟩))))
      have hmem : evenFourConcatVec a 1 0 ∈
          canonicalEvenMSubspace (m + 1) 1 (Nat.le_add_left 1 m) := by
        have hEq := (huniq W hdimW).mp (hf_eq.symm ▸ hMW)
        rw [← hEq]; exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      rw [← evenFourConcatZeroSubspace_canonicalEqualMSubspace m,
        evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff] at hmem; exact one_ne_zero hmem.2.1
  · rintro ⟨hno1, hno2⟩ W hdimW
    refine ⟨fun hMW ↦ ?_, fun hEq ↦ hEq ▸ isMSubspace_canonical_almostMMForm _ _ h⟩
    rw [hf_eq] at hMW
    rcases (isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff (k := m - 2)
        (show Module.finrank (ZMod 2) W = (m - 2) + 2 by omega)).mp hMW with
      ⟨V, hVdim, h1, h2, h3, h4, hW_eq⟩ | ⟨V, a, hVdim, h1, h2, h3, h4, hv, _⟩ |
      ⟨V, a, hVdim, h1, h2, h3, h4, hv, _⟩ | ⟨V, a, hVdim, h1, h2, h3, h4, hv, _⟩ |
      ⟨V, a, b, hVdim, h1, h2, h3, h4, hv, hab, _⟩
    · rw [hW_eq, (ha_uniq V (by omega)).mp ⟨h1, h2, h3, h4⟩,
        evenFourConcatZeroSubspace_canonicalEqualMSubspace]
    · exact False.elim (hno1 ⟨V, a, by omega, h1, h2, h3, h4, Or.inl hv⟩)
    · exact False.elim (hno1 ⟨V, a, by omega, h1, h2, h3, h4, Or.inr (Or.inl hv)⟩)
    · exact False.elim (hno1 ⟨V, a, by omega, h1, h2, h3, h4, Or.inr (Or.inr hv)⟩)
    · by_cases hm2 : m = 2
      · exact False.elim (hno2 hm2 ⟨a, b, hab⟩)
      · have hneV : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hVdim; omega
        obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneV
        exact False.elim (firstDeriv_equalMMForm_pair_ne_zero_of_deg_one _ _ hb.1 hb.2 hv0 b
          (hv v hvV).2.2.1)

private def ex56S1 (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![y 0 + y 1, y 0, y 1 + y 2 + y 3, y 0 + y 1 + y 2]
private def ex56S2 (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := ![y 1, y 0 + y 1, y 3, y 2 + y 3]
private def ex56S3 (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![y 1 + y 0 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3,
    y 0 + y 1 + y 0 * y 1 * y 2 + y 1 * y 3 + y 0 * y 1 * y 3,
    y 0 * y 2 + y 0 * y 1 * y 2 + y 3 + y 1 * y 3 + y 0 * y 1 * y 3 +
      y 0 * y 2 * y 3 + y 1 * y 2 * y 3,
    y 2 + y 0 * y 2 + y 0 * y 1 * y 2 + y 3 + y 0 * y 2 * y 3]
private def ex56H (z : Fin 6 → ZMod 2) : ZMod 2 := (fourConcatBit1 z + 1) * (fourConcatBit2 z + 1)

private lemma orth_pair_fin4_false {U : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hU : Module.finrank (ZMod 2) U = 3) {d₁ d₂ : Fin 4 → ZMod 2}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd12 : d₁ ≠ d₂)
    (h1 : ∀ u ∈ U, dotProduct u d₁ = 0) (h2 : ∀ u ∈ U, dotProduct u d₂ = 0) : False := by
  classical
  let T := Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ dotProduct u d₁ = 0 ∧ dotProduct u d₂ = 0
  have hdec : T.card = 4 := (by decide : ∀ a b : Fin 4 → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
    (Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦
      dotProduct u a = 0 ∧ dotProduct u b = 0).card = 4) d₁ d₂ hd₁ hd₂ hd12
  have hle : (Finset.univ.filter (fun u : Fin 4 → ZMod 2 ↦ u ∈ U)).card ≤ T.card :=
    Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h1 u (Finset.mem_filter.mp hu).2, h2 u (Finset.mem_filter.mp hu).2⟩
  have hUcard : Nat.card ↥U = (Finset.univ.filter (fun u : Fin 4 → ZMod 2 ↦ u ∈ U)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmod : Nat.card ↥U = 2 ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥U), hU, Nat.card_zmod]
  omega

/-- Joint non-vacuity witness on $\mathbb{F}_2^{10}$ ($m = 4$): there exist mappings
$\sigma_1, \sigma_2, \sigma_3 : \mathbb{F}_2^4 \to \mathbb{F}_2^4$ and
$h : \mathbb{F}_2^6 \to \mathbb{F}_2$ such that
$\phi = \sigma_1 \parallel \sigma_2 \parallel \sigma_3 \parallel (\sigma_1 + \sigma_2 + \sigma_3)$
induces a $2$-flat partition, $f(x, y') = x \cdot \phi(y') + h(y')$ is bent, hypotheses (a), (b),
and (c) hold, $\mathbb{F}_2^4 \times \{0_6\}$ is the unique $4$-dimensional $\mathcal{M}$-subspace
of $f$, and $f \in \mathcal{GMM}_6 \setminus \mathcal{M}^\#$. -/
theorem exists_bent_thm56_unique_mSubspace_m_eq_four :
    ∃ (σ₁ σ₂ σ₃ : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) (h : (Fin 6 → ZMod 2) → ZMod 2),
      let σ₄ := σ₁ + σ₂ + σ₃
      let φ := vecFourConcat σ₁ σ₂ σ₃ σ₄
      let f₁ := equalMMForm σ₁ (fun y ↦ h (fourConcatVec y 0 0))
      let f₂ := equalMMForm σ₂ (fun y ↦ h (fourConcatVec y 0 1))
      let f₃ := equalMMForm σ₃ (fun y ↦ h (fourConcatVec y 1 0))
      let f₄ := equalMMForm σ₄ (fun y ↦ h (fourConcatVec y 1 1))
      let f := almostMMForm (Nat.le_add_left 1 4) φ h
      IsTwoFlatPartition φ ∧ IsBentZMod2 f ∧
      (∀ V : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2),
        IsMSubspace f₁ V → IsMSubspace f₂ V → IsMSubspace f₃ V → IsMSubspace f₄ V →
          Module.finrank (ZMod 2) V ≤ 4) ∧
      (∀ V : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2), Module.finrank (ZMod 2) V = 4 →
        ((IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V) ↔
          V = canonicalEqualMSubspace 4)) ∧
      (Function.Bijective (σ₁ + σ₂) ∧ vecAlgDeg σ₂ = 1) ∧
      (∀ u : Fin 4 → ZMod 2,
        σ₁ ≠ translateMap u σ₂ ∧ σ₁ ≠ translateMap u σ₃ ∧ σ₂ ≠ translateMap u σ₃) ∧
      (∀ W : Submodule (ZMod 2) (Fin (2 * 5) → ZMod 2), Module.finrank (ZMod 2) W = 4 →
        (IsMSubspace f W ↔ W = canonicalEvenMSubspace 5 1 (Nat.le_add_left 1 4))) ∧
      f ∈ gmmClass 5 1 \ mmCompletedClass 5 := by
  refine ⟨ex56S1, ex56S2, ex56S3, ex56H, ?_⟩; dsimp only
  let σ₄ := ex56S1 + ex56S2 + ex56S3; let φ := vecFourConcat ex56S1 ex56S2 ex56S3 σ₄
  let h₁ : _ → ZMod 2 := fun y ↦ ex56H (fourConcatVec y 0 0)
  let h₂ : _ → ZMod 2 := fun y ↦ ex56H (fourConcatVec y 0 1)
  let h₃ : _ → ZMod 2 := fun y ↦ ex56H (fourConcatVec y 1 0)
  let h₄ : _ → ZMod 2 := fun y ↦ ex56H (fourConcatVec y 1 1)
  let f₁ := equalMMForm ex56S1 h₁; let f₂ := equalMMForm ex56S2 h₂
  let f₃ := equalMMForm ex56S3 h₃; let f₄ := equalMMForm σ₄ h₄
  let f := almostMMForm (Nat.le_add_left 1 4) φ ex56H
  have hS3_bij : Function.Bijective ex56S3 := (Finite.injective_iff_bijective).mp (by decide)
  have hS12_bij : Function.Bijective (ex56S1 + ex56S2) :=
    (Finite.injective_iff_bijective).mp (by decide)
  have hS3_P1 : HasPropP1 ex56S3 := by
    rw [hasPropP1_iff_forall_ne]; intro a b ha hb hab hsd
    obtain ⟨y, hy⟩ := (by decide : ∀ u w : Fin 4 → ZMod 2, u ≠ 0 → w ≠ 0 → u ≠ w →
      ∃ y : Fin 4 → ZMod 2, secondDeriv u w ex56S3 y ≠ 0) a b ha hb hab
    exact hy (congrFun hsd y)
  have hS2_deg : vecAlgDeg ex56S2 = 1 := by
    rw [vecAlgDeg_eq_one_iff_exists_ne_zero_linearMap]
    refine ⟨{ toFun := ex56S2
              map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [ex56S2] <;> ring
              map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [ex56S2] <;> ring },
      fun hL ↦ by have h1 := congrFun (congrArg (· ![1, 0, 0, 0]) hL) 1; simp [ex56S2] at h1,
      fun y ↦ by simp [ex56S2]⟩
  have hpart : IsTwoFlatPartition φ := by
    rw [isTwoFlatPartition_iff_card_four_and_sum_zero]; simp only [fiberFinset_def, φ, σ₄]; decide
  have hodd : HasOddFiberWeights φ ex56H := by
    rw [hasOddFiberWeights_iff_sum_eq_one]; simp only [fiberFinset_def, φ, σ₄]; decide
  have hbent : IsBentZMod2 f := (isBentZMod2_almostMMForm_iff _ φ ex56H).mpr ⟨hpart, hodd⟩
  have ha_max : ∀ V : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2),
      IsMSubspace f₁ V → IsMSubspace f₂ V → IsMSubspace f₃ V → IsMSubspace f₄ V →
        Module.finrank (ZMod 2) V ≤ 4 := fun V _ _ h3 _ ↦
    finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm (k := 0) (by decide) (by decide)
      hS3_P1 h₃ h3
  have ha_uniq : ∀ V : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2), Module.finrank (ZMod 2) V = 4 →
      ((IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V) ↔
        V = canonicalEqualMSubspace 4) := fun V hdim ↦
    ⟨fun ⟨_, _, h3, _⟩ ↦ ((unique_mSubspace_and_noLinearStructures_of_hasPropP1
      (by decide : 2 ≤ 4) hS3_bij hS3_P1 h₃).2 V hdim).mp h3, fun hEq ↦ hEq ▸
      ⟨isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
        isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
        isMSubspace_canonicalEqualMSubspace_equalMMForm _ _,
        isMSubspace_canonicalEqualMSubspace_equalMMForm _ _⟩⟩
  have hc : ∀ u : Fin 4 → ZMod 2, ex56S1 ≠ translateMap u ex56S2 ∧
      ex56S1 ≠ translateMap u ex56S3 ∧ ex56S2 ≠ translateMap u ex56S3 := by
    intro u; obtain ⟨⟨y1, h1⟩, ⟨y2, h2⟩, ⟨y3, h3⟩⟩ := (by decide : ∀ u : Fin 4 → ZMod 2,
      (∃ y, ex56S1 y ≠ ex56S2 (y + u)) ∧ (∃ y, ex56S1 y ≠ ex56S3 (y + u)) ∧
        (∃ y, ex56S2 y ≠ ex56S3 (y + u))) u
    exact ⟨fun e ↦ h1 (congrFun e y1), fun e ↦ h2 (congrFun e y2), fun e ↦ h3 (congrFun e y3)⟩
  have hS3_comp : ∀ a₁ : Fin 4 → ZMod 2, a₁ ≠ 0 → ∀ b₂ : Fin 4 → ZMod 2, b₂ ≠ 0 →
      ∃ y : Fin 4 → ZMod 2, dotProduct a₁ (firstDeriv b₂ ex56S3 y) ≠ 0 := by decide
  have hpair_two : ∀ a₂ : Fin 4 → ZMod 2,
      (∃ y₁ y₂, ex56S1 y₁ + ex56S2 (y₁ + a₂) ≠ 0 ∧ ex56S1 y₂ + ex56S2 (y₂ + a₂) ≠ 0 ∧
        ex56S1 y₁ + ex56S2 (y₁ + a₂) ≠ ex56S1 y₂ + ex56S2 (y₂ + a₂)) ∧
      (∃ y₁ y₂, ex56S1 y₁ + ex56S3 (y₁ + a₂) ≠ 0 ∧ ex56S1 y₂ + ex56S3 (y₂ + a₂) ≠ 0 ∧
        ex56S1 y₁ + ex56S3 (y₁ + a₂) ≠ ex56S1 y₂ + ex56S3 (y₂ + a₂)) ∧
      (∃ y₁ y₂, ex56S2 y₁ + ex56S3 (y₁ + a₂) ≠ 0 ∧ ex56S2 y₂ + ex56S3 (y₂ + a₂) ≠ 0 ∧
        ex56S2 y₁ + ex56S3 (y₁ + a₂) ≠ ex56S2 y₂ + ex56S3 (y₂ + a₂)) := by decide
  let pr₂ := LinearMap.snd (ZMod 2) (Fin 4 → ZMod 2) (Fin 4 → ZMod 2)
  let inl₁ := LinearMap.inl (ZMod 2) (Fin 4 → ZMod 2) (Fin 4 → ZMod 2)
  have hV'_bot : ∀ V' : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2),
      Module.finrank (ZMod 2) V' = 3 → IsMSubspace f₃ V' →
        (V'.map (equalBlockEquiv 4).symm.toLinearMap).map pr₂ = ⊥ := by
    intro V' hdimV' hM3; let e := equalBlockEquiv 4; let W := V'.map e.symm.toLinearMap
    have hMW : IsMSubspace (mmProdForm ex56S3 h₃) W :=
      (isMSubspace_evenMMForm_iff_mmProdForm (by decide : 0 ≤ 4) ex56S3 h₃ V').mp hM3
    by_contra hne_bot
    obtain ⟨_, ⟨⟨b₁, b₂⟩, hbW, rfl⟩, hb₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hU_bot : W.comap inl₁ = ⊥ := by
      rw [eq_bot_iff]; intro a₁ ha₁; rw [Submodule.mem_bot]; by_contra ha₁_ne
      obtain ⟨y, hy⟩ := hS3_comp a₁ ha₁_ne b₂ hb₂_ne
      have hsd := isMSubspace_iff_apply.mp hMW (a₁, 0) ha₁ (b₁, b₂) hbW (0, y)
      rw [secondDeriv_mmProdForm, dotProduct_comm (0 : Fin 4 → ZMod 2), dotProduct_zero, zero_add,
        add_zero, secondDeriv_zero_left, Pi.zero_apply,
        show firstDeriv 0 ex56S3 (y + b₂) = 0 by simp [firstDeriv_apply, add_self_zmod2],
        dotProduct_zero, add_zero, add_zero] at hsd; exact hy hsd
    have hpr₂_le1 : Module.finrank (ZMod 2) (W.map pr₂) ≤ 1 := by
      by_contra hgt1
      obtain ⟨c₂, hc₂_mem, hc₂_not⟩ : ∃ c₂ ∈ W.map pr₂,
          c₂ ∉ Submodule.span (ZMod 2) ({b₂} : Set (Fin 4 → ZMod 2)) := by
        by_contra! hall; have hle := Submodule.finrank_mono hall
        rw [finrank_span_singleton (K := ZMod 2) (show b₂ ≠ 0 from hb₂_ne)] at hle; omega
      rcases hc₂_mem with ⟨⟨c₁, c₂'⟩, hcW, hc_eq⟩; dsimp [pr₂] at hc_eq; subst hc_eq
      exact (hasPropP1_iff_forall_ne.mp hS3_P1) b₂ c₂' hb₂_ne
        (fun h0 ↦ hc₂_not (h0 ▸ Submodule.zero_mem _))
        (fun h ↦ hc₂_not (h ▸ Submodule.subset_span (Set.mem_singleton _)))
        (secondDeriv_snd_eq_zero_of_isMSubspace_mmProdForm hMW hbW hcW)
    have hrn := finrank_map_snd_add_finrank_comap_inl_prod W
    change Module.finrank (ZMod 2) (W.map pr₂) + Module.finrank (ZMod 2) (W.comap inl₁) =
      Module.finrank (ZMod 2) W at hrn
    rw [hU_bot, finrank_bot, add_zero, LinearEquiv.finrank_map_eq, hdimV'] at hrn; omega
  have huniq_W : ∀ W : Submodule (ZMod 2) (Fin (2 * 5) → ZMod 2), Module.finrank (ZMod 2) W = 4 →
      (IsMSubspace f W ↔ W = canonicalEvenMSubspace 5 1 (Nat.le_add_left 1 4)) := by
    have hiff := thm56_unique_maximal_mSubspace_iff (by decide : 2 ≤ 4) ex56H ha_uniq
      ⟨hS12_bij, hS2_deg⟩
    dsimp only at hiff; rw [hiff]; refine ⟨?_, fun h42 ↦ by omega⟩
    rintro ⟨V', a, hdimV', _, _, hM3, _, hpair⟩
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (equalBlockEquiv 4).surjective a
    let W := V'.map (equalBlockEquiv 4).symm.toLinearMap; let U₁ := W.comap inl₁
    have hdimU₁ : Module.finrank (ZMod 2) U₁ = 3 := by
      have hrn := finrank_map_snd_add_finrank_comap_inl_prod W
      change Module.finrank (ZMod 2) (W.map pr₂) + Module.finrank (ZMod 2) U₁ =
        Module.finrank (ZMod 2) W at hrn
      rw [hV'_bot V' hdimV' hM3, finrank_bot, zero_add, LinearEquiv.finrank_map_eq, hdimV'] at hrn
      exact hrn
    have hcontra_pair : ∀ (σᵢ σⱼ : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) (hᵢ hⱼ : _ → ZMod 2),
        (∀ v ∈ V', firstDeriv v (equalMMForm σᵢ hᵢ) +
          firstDeriv v (translateMap (equalBlockEquiv 4 (a₁, a₂)) (equalMMForm σⱼ hⱼ)) = 0) →
        (∃ y₁ y₂, σᵢ y₁ + σⱼ (y₁ + a₂) ≠ 0 ∧ σᵢ y₂ + σⱼ (y₂ + a₂) ≠ 0 ∧
          σᵢ y₁ + σⱼ (y₁ + a₂) ≠ σᵢ y₂ + σⱼ (y₂ + a₂)) → False := by
      rintro σᵢ σⱼ hᵢ hⱼ hall ⟨y₁, y₂, h1, h2, h12⟩
      have horth : ∀ y : Fin 4 → ZMod 2, ∀ u ∈ U₁, dotProduct u (σᵢ y + σⱼ (y + a₂)) = 0 := by
        intro y u hu; rcases hu with ⟨z, hzV', hz_eq⟩
        have hv : equalBlockEquiv 4 (u, 0) ∈ V' := by
          have heq := congrArg (equalBlockEquiv 4) hz_eq
          change (equalBlockEquiv 4) ((equalBlockEquiv 4).symm z) =
            (equalBlockEquiv 4) (u, 0) at heq
          rw [LinearEquiv.apply_symm_apply] at heq; exact heq ▸ hzV'
        have hz0 := congrFun (hall _ hv) (equalBlockEquiv 4 (0, y))
        rw [firstDeriv_equalMMForm_pair_zero_left, Pi.zero_apply] at hz0; exact hz0
      exact orth_pair_fin4_false hdimU₁ h1 h2 h12 (horth y₁) (horth y₂)
    rcases hpair with hp | hp | hp
    · exact hcontra_pair ex56S1 ex56S2 h₁ h₂ (fun v hv ↦ (hp v hv).1) (hpair_two a₂).1
    · exact hcontra_pair ex56S1 ex56S3 h₁ h₃ (fun v hv ↦ (hp v hv).1) (hpair_two a₂).2.1
    · exact hcontra_pair ex56S2 ex56S3 h₂ h₃ (fun v hv ↦ (hp v hv).2) (hpair_two a₂).2.2
  have hcore := thm56_finrank_le_and_not_mem_mmCompletedClass (by decide : 1 ≤ 4) ex56H
    ha_max ha_uniq ⟨hS12_bij, hS2_deg⟩ hc
  exact ⟨hpart, hbent, ha_max, ha_uniq, ⟨hS12_bij, hS2_deg⟩, hc, huniq_W,
    almostMMForm_mem_gmmClass (Nat.le_add_left 1 4) φ ex56H, hcore.2.2 hbent⟩

end Papers.arxiv_2508_14265
