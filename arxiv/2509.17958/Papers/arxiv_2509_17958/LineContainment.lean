module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edyta Bartnicka, "Tops of graphs of projective codes", arXiv:2509.17958 (v1),
https://arxiv.org/abs/2509.17958v1. Original paper copyright (c) 2025 Edyta Bartnicka, licensed
under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2509_17958.DualHyperplane

/-!
# Subspace Enumeration and Grassmann Lines Containing Projective Code Tops

This module formalizes the Gaussian $q$-binomial product and quotient formulas for subspace counts
in $F_q^n$ together with the complete characterization and enumeration of Grassmann lines of
$\mathrm{Gr}_F(k, F^n)$ containing a restricted projective top $\langle U]_k^\Pi$ in terms of the
rank $\dim_F \langle Y \rangle \in \{0, 1, 2\}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_17958.qBinom_mul_prod_pow_sub_one`,
  `Papers.arxiv_2509_17958.qBinom_eq_div_prod_pow_sub_one`,
  `Papers.arxiv_2509_17958.qBinom_one_right_eq_div`,
  `Papers.arxiv_2509_17958.natCard_grassmannian_fin_fun`,
  `Papers.arxiv_2509_17958.natCard_grassmannian_one_eq_hyperplane`,
  `Papers.arxiv_2509_17958.natCard_grassmannian_succ_le_eq`:
  explicit $q$-binomial product/quotient identities and subspace counts in $F_q^n$.
* `Papers.arxiv_2509_17958.exists_isLine_projTopSet_subset_iff`:
  $\langle U]_k^\Pi$ is contained in a Grassmann line iff $\dim_F \langle Y \rangle \le 2$.
* `Papers.arxiv_2509_17958.forall_isLine_projTopSet_subset_iff`:
  $\langle U]_k^\Pi$ is contained in every Grassmann line if and only if
  $\dim_F \langle Y \rangle = 0$.
* `Papers.arxiv_2509_17958.natCard_isLine_mem_eq`,
  `Papers.arxiv_2509_17958.natCard_isLine_projTopSet_subset_eq_qBinom_iff`:
  $\langle U]_k^\Pi$ is contained in precisely $[k]_q [n - k]_q$ Grassmann lines if and only if
  $\dim_F \langle Y \rangle = 1$.
* `Papers.arxiv_2509_17958.isLine_and_projTopSet_subset_iff_eq_interval`,
  `Papers.arxiv_2509_17958.existsUnique_isLine_projTopSet_subset_iff`,
  `Papers.arxiv_2509_17958.natCard_isLine_projTopSet_subset_eq_one_iff`:
  $\langle U]_k^\Pi$ is contained in a unique Grassmann line if and only if
  $\dim_F \langle Y \rangle = 2$, in which case that line is $[\bigcap_{y \in Y} C(y), U]_k$.

## Source correspondence

Formalizes Section 2 (lines 86–93) and Theorem 1 (`\label{liney}`, lines 184–204) of
`Tops_of_graphs_of_projective_codes.tex` (`arXiv:2509.17958v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

/-! ### 1. Gaussian $q$-binomial product formulas and subspace counts in $F_q^n$ -/

section SubspaceCounts

/-- Multiplicative product identity for the Gaussian $q$-binomial coefficient:
$\binom{n}{k}_q \prod_{i = 0}^{k - 1} (q^{i + 1} - 1) = \prod_{i = 0}^{k - 1} (q^{n - i} - 1)$. -/
theorem qBinom_mul_prod_pow_sub_one (q n k : ℕ) :
    qBinom q n k * ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) := by
  induction k with
  | zero => simp [qBinom_zero_right]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm (qBinom q n (k + 1)),
      qBinom_mul_pow_sub_one, mul_right_comm, ih, Finset.prod_range_succ]

/-- For $q \ge 2$, the Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ equals the quotient
$\bigl(\prod_{i = 0}^{k - 1} (q^{n - i} - 1)\bigr) /
\bigl(\prod_{i = 0}^{k - 1} (q^{i + 1} - 1)\bigr)$. -/
theorem qBinom_eq_div_prod_pow_sub_one {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) :
    qBinom q n k =
      (∏ i ∈ Finset.range k, (q ^ (n - i) - 1)) /
        ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := by
  have hpos : 0 < ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have hle : 2 ≤ q ^ (i + 1) := le_trans hq (Nat.le_self_pow (Nat.succ_ne_zero i) q)
    omega
  rw [← qBinom_mul_prod_pow_sub_one q n k, Nat.mul_div_cancel _ hpos]

/-- For $q \ge 2$, the Gaussian $q$-integer $[n]_q = \binom{n}{1}_q$ equals
$(q^n - 1) / (q - 1)$. -/
theorem qBinom_one_right_eq_div {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    qBinom q n 1 = (q ^ n - 1) / (q - 1) := by
  rw [← qBinom_one_right_mul_sub_one q n, Nat.mul_div_cancel _ (by omega)]

/-- Over a finite field $F$ of cardinality $q$, the ambient space $F^n$ contains precisely
$\binom{n}{k}_q$ subspaces of dimension $k$. -/
theorem natCard_grassmannian_fin_fun {F : Type*} [Field F] [Fintype F] (n k : ℕ) :
    Nat.card (Grassmannian F k (Fin n → F)) = qBinom (Fintype.card F) n k := by
  rw [natCard_grassmannian, Nat.card_eq_fintype_card, Module.finrank_fin_fun]

/-- Over a finite field $F$ of cardinality $q$ and $n \ge 1$, the number of $1$-dimensional
subspaces of $F^n$ equals the number of hyperplanes ($(n - 1)$-dimensional subspaces) of $F^n$,
namely $\binom{n}{1}_q = \binom{n}{n - 1}_q = (q^n - 1) / (q - 1)$. -/
theorem natCard_grassmannian_one_eq_hyperplane {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    Nat.card (Grassmannian F 1 (Fin n → F)) = Nat.card (Grassmannian F (n - 1) (Fin n → F)) ∧
      Nat.card (Grassmannian F 1 (Fin n → F)) = qBinom (Fintype.card F) n 1 ∧
      qBinom (Fintype.card F) n 1 = (Fintype.card F ^ n - 1) / (Fintype.card F - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [natCard_grassmannian_fin_fun, natCard_grassmannian_fin_fun, qBinom_symm (Fintype.card F) hn]
  exact ⟨rfl, rfl, qBinom_one_right_eq_div hq n⟩

/-- Over a finite field $F$ of cardinality $q$, the number of $(k + 1)$-dimensional subspaces of
$F^n$ containing a fixed $k$-dimensional subspace $K_0 \in \mathrm{Gr}_F(k, F^n)$ equals
$[n - k]_q = \binom{n - k}{1}_q$. -/
theorem natCard_grassmannian_succ_le_eq {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (K₀ : Grassmannian F k (Fin n → F)) :
    Nat.card {U : Grassmannian F (k + 1) (Fin n → F) // K₀.submodule ≤ U.submodule} =
      qBinom (Fintype.card F) (n - k) 1 := by
  simpa only [starSet_def, Set.coe_ofPred, Nat.card_eq_fintype_card, Module.finrank_fin_fun] using
    natCard_starSet K₀ 1

end SubspaceCounts

/-! ### 2. Grassmann lines containing $\langle U]_k^\Pi$ -/

section LineContainment

private lemma projTopSet_subset_interval_iff {F : Type*} [Field F] {n k : ℕ}
    {U : Grassmannian F (k + 1) (Fin n → F)} (hU : U ∈ projCodes F n (k + 1))
    {M : Matrix (Fin (k + 1)) (Fin n) F} (hM : IsGeneratorMatrix U.submodule M)
    {S U' : Submodule F (Fin n → F)} :
    projTopSet F n k U.submodule ⊆ interval k S U' ↔
      S ≤ (⨅ y ∈ projDualSet M, codeHyperplane M y) ∧
        ∀ K ∈ projTopSet F n k U.submodule, K.submodule ≤ U' := by
  rw [iInf_codeHyperplane_eq_iInf_projTopSet hU hM]
  simp only [Set.subset_def, mem_interval_iff, le_iInf₂_iff]
  exact ⟨fun h ↦ ⟨fun K hK ↦ (h K hK).1, fun K hK ↦ (h K hK).2⟩,
    fun ⟨h₁, h₂⟩ K hK ↦ ⟨h₁ K hK, h₂ K hK⟩⟩

private lemma exists_finrank_eq_of_le_submodule {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {A : Submodule F V} [FiniteDimensional F A]
    {r : ℕ} (hr : r ≤ Module.finrank F A) :
    ∃ W : Grassmannian F r V, W.submodule ≤ A := by
  obtain ⟨w, _, hwdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F A) (h := r)
    (by simpa using hr)
  refine ⟨⟨w.map A.subtype,
    Module.Finite.equiv (w.equivMapOfInjective A.subtype A.injective_subtype), ?_⟩,
    Submodule.map_subtype_le A w⟩
  rw [← (w.equivMapOfInjective A.subtype A.injective_subtype).finrank_eq, hwdim]

private lemma exists_two_disjoint_lines_of_mem {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) (K₀ : Grassmannian F k (Fin n → F)) :
    ∃ L₁ L₂ : Set (Grassmannian F k (Fin n → F)),
      IsLine L₁ ∧ IsLine L₂ ∧ K₀ ∈ L₁ ∧ K₀ ∉ L₂ := by
  obtain ⟨S₁, hS₁K₀⟩ := exists_finrank_eq_of_le_submodule (A := K₀.submodule) (r := k - 1)
    (by rw [K₀.finrank_submodule]; omega)
  have hfinV : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  have hK₀_dim : Module.finrank F K₀.submodule = k := K₀.finrank_submodule
  obtain ⟨U₁, hdimU₁, hinfU₁⟩ := Submodule.exists_finrank_eq_add_and_inf_eq
    K₀.submodule K₀.submodule le_rfl (d := 1)
    (by rw [hfinV, hK₀_dim]; omega)
  have hK₀U₁ : K₀.submodule ≤ U₁ := hinfU₁ ▸ inf_le_left
  let L₁ : Set (Grassmannian F k (Fin n → F)) := interval k S₁.submodule U₁
  have hL₁ : IsLine L₁ :=
    isLine_interval (hS₁K₀.trans hK₀U₁) (by rw [S₁.finrank_submodule]; omega)
      (by rw [hdimU₁, hK₀_dim])
  have hK₀L₁ : K₀ ∈ L₁ := mem_interval_iff.mpr ⟨hS₁K₀, hK₀U₁⟩
  obtain ⟨U₂, hdimU₂, hinfU₂⟩ := Submodule.exists_finrank_eq_add_and_inf_eq
    K₀.submodule S₁.submodule hS₁K₀ (d := 2) (by rw [hfinV, hK₀_dim]; omega)
  let L₂ : Set (Grassmannian F k (Fin n → F)) := interval k S₁.submodule U₂
  have hL₂ : IsLine L₂ :=
    isLine_interval (hinfU₂ ▸ inf_le_left) (by rw [S₁.finrank_submodule]; omega)
      (by rw [hdimU₂, S₁.finrank_submodule]; omega)
  have hK₀_not_L₂ : K₀ ∉ L₂ := by
    intro hmem
    have heq := inf_eq_right.mpr (mem_interval_iff.mp hmem).2
    rw [hinfU₂] at heq
    have d1 := S₁.finrank_submodule
    have d2 := K₀.finrank_submodule
    rw [heq] at d1
    omega
  exact ⟨L₁, L₂, hL₁, hL₂, hK₀L₁, hK₀_not_L₂⟩

private lemma exists_two_lines_containing_singleton {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (K₀ : Grassmannian F k (Fin n → F)) (hK₀U : K₀.submodule ≤ U.submodule) :
    ∃ L₁ L₂ : Set (Grassmannian F k (Fin n → F)),
      IsLine L₁ ∧ IsLine L₂ ∧ K₀ ∈ L₁ ∧ K₀ ∈ L₂ ∧ L₁ ≠ L₂ := by
  obtain ⟨S₁, hS₁K₀⟩ := exists_finrank_eq_of_le_submodule (A := K₀.submodule) (r := k - 1)
    (by rw [K₀.finrank_submodule]; omega)
  let L₁ : Set (Grassmannian F k (Fin n → F)) := interval k S₁.submodule U.submodule
  have hL₁ : IsLine L₁ :=
    isLine_interval (hS₁K₀.trans hK₀U) (by rw [S₁.finrank_submodule]; omega) U.finrank_submodule
  have hK₀L₁ : K₀ ∈ L₁ := mem_interval_iff.mpr ⟨hS₁K₀, hK₀U⟩
  obtain ⟨U₂, hdimU₂, hinfU₂⟩ := Submodule.exists_finrank_eq_add_and_inf_eq
    U.submodule K₀.submodule hK₀U (d := 1)
    (by rw [Module.finrank_fin_fun, U.finrank_submodule]; omega)
  have hK₀U₂ : K₀.submodule ≤ U₂ := hinfU₂ ▸ inf_le_left
  let L₂ : Set (Grassmannian F k (Fin n → F)) := interval k S₁.submodule U₂
  have hL₂ : IsLine L₂ :=
    isLine_interval (hS₁K₀.trans hK₀U₂) (by rw [S₁.finrank_submodule]; omega)
      (by rw [hdimU₂, K₀.finrank_submodule])
  have hK₀L₂ : K₀ ∈ L₂ := mem_interval_iff.mpr ⟨hS₁K₀, hK₀U₂⟩
  have hne : L₁ ≠ L₂ := by
    intro heq
    have hSU_eq := (interval_eq_interval_iff_of_line
      (hS₁K₀.trans hK₀U) (by rw [S₁.finrank_submodule]; omega) U.finrank_submodule
      (hS₁K₀.trans hK₀U₂) (by rw [S₁.finrank_submodule]; omega)
      (by rw [hdimU₂, K₀.finrank_submodule])).mp heq
    have hinf_eq : U₂ ⊓ U.submodule = U.submodule := inf_eq_right.mpr hSU_eq.2.le
    rw [hinfU₂] at hinf_eq
    have d1 := K₀.finrank_submodule
    have d2 := U.finrank_submodule
    rw [hinf_eq] at d1
    omega
  exact ⟨L₁, L₂, hL₁, hL₂, hK₀L₁, hK₀L₂, hne⟩

private lemma projDualSet_nonempty_of_finrank_span_ne_zero {F : Type*} [Field F] {n k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin n) F}
    (h : Module.finrank F (Submodule.span F (projDualSet M)) ≠ 0) :
    (projDualSet M).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  exact h (finrank_span_projDualSet_eq_zero_iff.mpr hemp)

private lemma finite_grassmannian_of_finite {F : Type*} [Field F] [Finite F] {n k : ℕ} :
    Finite (Grassmannian F k (Fin n → F)) := by
  let e :
      Grassmannian F k (Fin n → F) ≃
        {b : Submodule F (Fin n → F) // Module.finrank F b = k} :=
    ⟨fun W ↦ ⟨W.submodule, W.finrank_submodule⟩, fun b ↦ ⟨b.1, inferInstance, b.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Finite.of_equiv _ e.symm

/-- For $1 < k$, a $(k + 1)$-dimensional projective code $U \in \Pi(n, k + 1)$ with generator
matrix $M$, and $Y = \mathrm{projDualSet}\, M$, the restricted top $\langle U]_k^\Pi$ is contained
in a Grassmann line of $\mathrm{Gr}_F(k, F^n)$ if and only if $\dim_F \langle Y \rangle \le 2$. -/
theorem exists_isLine_projTopSet_subset_iff {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M) :
    (∃ L : Set (Grassmannian F k (Fin n → F)), IsLine L ∧ projTopSet F n k U.submodule ⊆ L) ↔
      Module.finrank F (Submodule.span F (projDualSet M)) ≤ 2 := by
  constructor
  · rintro ⟨L, hL, hsub⟩
    obtain ⟨S, U', _, _, hSdim, _, rfl⟩ := isLine_iff.mp hL
    by_cases hY : (projDualSet M).Nonempty
    · have hS_le : S ≤ ⨅ y ∈ projDualSet M, codeHyperplane M y :=
        ((projTopSet_subset_interval_iff hU hM).mp hsub).1
      have hfdI : FiniteDimensional F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) :=
        Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le hM hY)
      have hS_le_I : Module.finrank F S ≤
          Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) :=
        Submodule.finrank_mono hS_le
      have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hY
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hY
      rw [finrank_span_projDualSet_eq_zero_iff.mpr hY]
      omega
  · intro hle2
    rcases Nat.le_succ_iff.mp hle2 with hle1 | heq2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hemp := (projTopSet_eq_empty_iff_finrank_span_eq_zero hU hM).mpr h0
        obtain ⟨S, hSU⟩ := exists_finrank_eq_of_le_submodule (A := U.submodule)
          (r := k - 1) (by rw [U.finrank_submodule]; omega)
        refine ⟨interval k S.submodule U.submodule,
          isLine_interval hSU (by rw [S.finrank_submodule]; omega) U.finrank_submodule, ?_⟩
        rw [hemp]
        exact Set.empty_subset _
      · obtain ⟨K₀, hK₀, huniq⟩ := (finrank_span_projDualSet_eq_one_iff hU hM).mp h1
        obtain ⟨S, hSK₀⟩ := exists_finrank_eq_of_le_submodule (A := K₀.submodule)
          (r := k - 1) (by rw [K₀.finrank_submodule]; omega)
        have hK₀U : K₀.submodule ≤ U.submodule := (mem_projTopSet_iff.mp hK₀).1
        refine ⟨interval k S.submodule U.submodule,
          isLine_interval (hSK₀.trans hK₀U) (by rw [S.finrank_submodule]; omega)
            U.finrank_submodule, fun K hK ↦ ?_⟩
        rw [huniq K hK]
        exact mem_interval_iff.mpr ⟨hSK₀, hK₀U⟩
    · have hYne := projDualSet_nonempty_of_finrank_span_ne_zero (M := M) (by omega)
      have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
      have hI_le_U : (⨅ y ∈ projDualSet M, codeHyperplane M y) ≤ U.submodule :=
        biInf_codeHyperplane_le hM hYne
      have hI_dim : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k - 1 := by
        have h1 : Module.finrank F (Submodule.span F (projDualSet M)) = 2 := by omega
        rw [h1] at hsum
        omega
      refine ⟨interval k (⨅ y ∈ projDualSet M, codeHyperplane M y) U.submodule,
        isLine_interval hI_le_U (by omega) U.finrank_submodule,
        (projTopSet_subset_interval_iff hU hM).mpr
          ⟨le_rfl, fun K hK ↦ (mem_projTopSet_iff.mp hK).1⟩⟩

/-- For $1 < k < n - 1$ and a $(k + 1)$-dimensional projective code $U \in \Pi(n, k + 1)$ with
generator matrix $M$, the restricted top $\langle U]_k^\Pi$ is contained in every Grassmann line of
$\mathrm{Gr}_F(k, F^n)$ if and only if $\dim_F \langle Y \rangle = 0$. -/
theorem forall_isLine_projTopSet_subset_iff {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M) :
    (∀ L : Set (Grassmannian F k (Fin n → F)), IsLine L → projTopSet F n k U.submodule ⊆ L) ↔
      Module.finrank F (Submodule.span F (projDualSet M)) = 0 := by
  rw [← projTopSet_eq_empty_iff_finrank_span_eq_zero hU hM]
  constructor
  · intro hall
    by_contra hne
    obtain ⟨K₀, hK₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, L₂, _, hL₂, _, hK₀_not_L₂⟩ := exists_two_disjoint_lines_of_mem hk hkn K₀
    exact hK₀_not_L₂ (hall L₂ hL₂ hK₀)
  · intro hemp L _
    rw [hemp]
    exact Set.empty_subset _

/-- Over a finite field $F$ of cardinality $q$, for $1 \le k$, the number of Grassmann lines of
$\mathrm{Gr}_F(k, F^n)$ passing through a fixed point $K_0 \in \mathrm{Gr}_F(k, F^n)$ equals
$[k]_q [n - k]_q$. -/
theorem natCard_isLine_mem_eq {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : 1 ≤ k) (K₀ : Grassmannian F k (Fin n → F)) :
    Nat.card {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ K₀ ∈ L} =
      qBinom (Fintype.card F) k 1 * qBinom (Fintype.card F) (n - k) 1 := by
  classical
  let P :=
    {p : Grassmannian F (k - 1) (Fin n → F) × Grassmannian F (k + 1) (Fin n → F) //
      p.1.submodule ≤ K₀.submodule ∧ K₀.submodule ≤ p.2.submodule}
  let f : P → {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ K₀ ∈ L} := fun p ↦
    ⟨interval k p.1.1.submodule p.1.2.submodule,
      isLine_interval (p.2.1.trans p.2.2) (by rw [p.1.1.finrank_submodule]; omega)
        p.1.2.finrank_submodule,
      mem_interval_iff.mpr p.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨L, hL, hK₀L⟩ ↦ ?_⟩
    · have heq := congr_arg Subtype.val h
      simp only [f] at heq
      have hSU := (interval_eq_interval_iff_of_line
        (p₁.2.1.trans p₁.2.2) (by rw [p₁.1.1.finrank_submodule]; omega) p₁.1.2.finrank_submodule
        (p₂.2.1.trans p₂.2.2) (by rw [p₂.1.1.finrank_submodule]; omega) p₂.1.2.finrank_submodule).mp
        heq
      exact Subtype.ext (Prod.ext (Grassmannian.ext hSU.1) (Grassmannian.ext hSU.2))
    · obtain ⟨S, U, _, rfl⟩ := (isLine_iff_exists_grassmannian hk).mp hL
      exact ⟨⟨(S, U), mem_interval_iff.mp hK₀L⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  let e : P ≃
      {S : Grassmannian F (k - 1) (Fin n → F) // S.submodule ≤ K₀.submodule} ×
        {U : Grassmannian F (k + 1) (Fin n → F) // K₀.submodule ≤ U.submodule} :=
    { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_grassmannian_succ_le_eq K₀]
  let eS :
      {S : Grassmannian F (k - 1) (Fin n → F) // S.submodule ≤ K₀.submodule} ≃
        {S : Submodule F (Fin n → F) // S ≤ K₀.submodule ∧ Module.finrank F S = k - 1} :=
    { toFun := fun S ↦ ⟨S.1.submodule, S.2, S.1.finrank_submodule⟩
      invFun := fun S ↦ ⟨⟨S.1, Submodule.finiteDimensional_of_le S.2.1, S.2.2⟩, S.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eS, Submodule.natCard_le_and_finrank_eq K₀.submodule (k - 1),
    K₀.finrank_submodule, Nat.card_eq_fintype_card]
  have hsym := qBinom_symm (Fintype.card F) (Nat.sub_le k 1)
  rw [show k - (k - 1) = 1 by omega] at hsym
  rw [hsym]

/-- Over a finite field $F$ of cardinality $q$, for $1 < k < n - 1$ and a $(k + 1)$-dimensional
projective code $U \in \Pi(n, k + 1)$ with generator matrix $M$, the restricted top
$\langle U]_k^\Pi$ is contained in precisely $[k]_q [n - k]_q$ Grassmann lines of
$\mathrm{Gr}_F(k, F^n)$ if and only if $\dim_F \langle Y \rangle = 1$. -/
theorem natCard_isLine_projTopSet_subset_eq_qBinom_iff {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M) :
    Nat.card {L : Set (Grassmannian F k (Fin n → F)) //
        IsLine L ∧ projTopSet F n k U.submodule ⊆ L} =
      qBinom (Fintype.card F) k 1 * qBinom (Fintype.card F) (n - k) 1 ↔
      Module.finrank F (Submodule.span F (projDualSet M)) = 1 := by
  classical
  have hfin_all : Finite {L : Set (Grassmannian F k (Fin n → F)) // IsLine L} := by
    have : Finite (Grassmannian F k (Fin n → F)) := finite_grassmannian_of_finite
    exact Subtype.finite
  have hlt_total :
      qBinom (Fintype.card F) k 1 * qBinom (Fintype.card F) (n - k) 1 <
        Nat.card {L : Set (Grassmannian F k (Fin n → F)) // IsLine L} := by
    obtain ⟨S₀, hS₀U⟩ := exists_finrank_eq_of_le_submodule (A := U.submodule) (r := k - 1)
      (by rw [U.finrank_submodule]; omega)
    obtain ⟨K₀, _, _, _, _⟩ := exists_ne_mem_of_isLine
      (isLine_interval hS₀U (by rw [S₀.finrank_submodule]; omega) U.finrank_submodule)
    obtain ⟨_, L₂, _, hL₂, _, hK₀_not⟩ := exists_two_disjoint_lines_of_mem hk hkn K₀
    let ι :
        {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ K₀ ∈ L} →
          {L : Set (Grassmannian F k (Fin n → F)) // IsLine L} :=
      fun L ↦ ⟨L.1, L.2.1⟩
    have hι_inj : Function.Injective ι := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have hab : a = b := congr_arg Subtype.val h
      subst hab; rfl
    have hnot_range : ⟨L₂, hL₂⟩ ∉ Set.range ι := by
      rintro ⟨⟨L, _, hK₀L⟩, hLeq⟩
      have heq : L = L₂ := congr_arg Subtype.val hLeq
      exact hK₀_not (heq ▸ hK₀L)
    let _ : Fintype {L : Set (Grassmannian F k (Fin n → F)) // IsLine L} := Fintype.ofFinite _
    let _ : Fintype {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ K₀ ∈ L} :=
      Fintype.ofFinite _
    rw [← natCard_isLine_mem_eq (by omega) K₀, ← Fintype.card_eq_nat_card,
      ← Fintype.card_eq_nat_card]
    exact Fintype.card_lt_of_injective_of_notMem ι hι_inj hnot_range
  constructor
  · intro hcard
    have hle2 : Module.finrank F (Submodule.span F (projDualSet M)) ≤ 2 := by
      rw [← exists_isLine_projTopSet_subset_iff hk hU hM]
      by_contra hnone
      have hc0 : Nat.card
          {L : Set (Grassmannian F k (Fin n → F)) //
            IsLine L ∧ projTopSet F n k U.submodule ⊆ L} = 0 := by
        rw [Nat.card_eq_zero]
        exact Or.inl ⟨fun ⟨L, hL⟩ ↦ hnone ⟨L, hL⟩⟩
      have hpos :
          0 < qBinom (Fintype.card F) k 1 * qBinom (Fintype.card F) (n - k) 1 :=
        Nat.mul_pos (Nat.qBinom_pos _ (by omega)) (Nat.qBinom_pos _ (by omega))
      omega
    rcases Nat.lt_trichotomy (Module.finrank F (Submodule.span F (projDualSet M))) 1 with
        h0 | h1 | hgt
    · have h0' : Module.finrank F (Submodule.span F (projDualSet M)) = 0 := by omega
      have hall := (forall_isLine_projTopSet_subset_iff hk hkn hU hM).mpr h0'
      let e :
          {L : Set (Grassmannian F k (Fin n → F)) //
              IsLine L ∧ projTopSet F n k U.submodule ⊆ L} ≃
            {L : Set (Grassmannian F k (Fin n → F)) // IsLine L} :=
        { toFun := fun L ↦ ⟨L.1, L.2.1⟩
          invFun := fun L ↦ ⟨L.1, L.2, hall L.1 L.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e] at hcard
      omega
    · exact h1
    · exfalso
      obtain ⟨K₁, K₂, hne12, hK₁, hK₂⟩ :=
        (two_le_finrank_span_projDualSet_iff hU hM).mp (by omega)
      have hsubsingleton :
          Subsingleton
            {L : Set (Grassmannian F k (Fin n → F)) //
              IsLine L ∧ projTopSet F n k U.submodule ⊆ L} := by
        refine ⟨fun ⟨L₁, hL₁, hsub₁⟩ ⟨L₂, hL₂, hsub₂⟩ ↦ ?_⟩
        obtain ⟨S₁, U₁, _, _, hS₁, hU₁, hL₁eq⟩ := isLine_iff.mp hL₁
        obtain ⟨S₂, U₂, _, _, hS₂, hU₂, hL₂eq⟩ := isLine_iff.mp hL₂
        have h12_1 := inf_eq_and_sup_eq_of_mem_interval_of_ne hS₁ hU₁
          (hL₁eq ▸ hsub₁ hK₁) (hL₁eq ▸ hsub₁ hK₂) hne12
        have h12_2 := inf_eq_and_sup_eq_of_mem_interval_of_ne hS₂ hU₂
          (hL₂eq ▸ hsub₂ hK₁) (hL₂eq ▸ hsub₂ hK₂) hne12
        refine Subtype.ext (hL₁eq.trans (Eq.trans ?_ hL₂eq.symm))
        rw [← h12_1.1, ← h12_1.2, h12_2.1, h12_2.2]
      have hc1 :
          Nat.card {L : Set (Grassmannian F k (Fin n → F)) //
              IsLine L ∧ projTopSet F n k U.submodule ⊆ L} ≤ 1 := by
        have := Fintype.ofFinite
          {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ projTopSet F n k U.submodule ⊆ L}
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr hsubsingleton
      have h1_lt : 1 < qBinom (Fintype.card F) k 1 * qBinom (Fintype.card F) (n - k) 1 := by
        have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
        have hk1 : 1 < qBinom (Fintype.card F) k 1 := by
          rw [qBinom_one_right, show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
          simp only [pow_zero]
          have hpos : 0 < ∑ x ∈ Finset.range (k - 1), Fintype.card F ^ (x + 1) :=
            Finset.sum_pos (fun x _ ↦ pow_pos (by omega) _) ⟨0, Finset.mem_range.mpr (by omega)⟩
          omega
        have hnk1 : 1 ≤ qBinom (Fintype.card F) (n - k) 1 := Nat.qBinom_pos _ (by omega)
        exact lt_of_lt_of_le hk1 (Nat.le_mul_of_pos_right _ hnk1)
      omega
  · intro h1
    obtain ⟨K₀, hK₀, huniq⟩ := (finrank_span_projDualSet_eq_one_iff hU hM).mp h1
    have heq :
        {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ projTopSet F n k U.submodule ⊆ L} ≃
          {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ K₀ ∈ L} :=
      { toFun := fun L ↦ ⟨L.1, L.2.1, L.2.2 hK₀⟩
        invFun := fun L ↦ ⟨L.1, L.2.1, fun K hK ↦ (huniq K hK) ▸ L.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, natCard_isLine_mem_eq (by omega) K₀]

/-- When $\dim_F \langle Y \rangle = 2$ for a $(k + 1)$-dimensional projective code
$U \in \Pi(n, k + 1)$ ($1 < k$) with generator matrix $M$, the subspace interval
$[\bigcap_{y \in Y} C(y), U]_k$ is a Grassmann line and is the unique Grassmann line containing
$\langle U]_k^\Pi$. -/
theorem isLine_and_projTopSet_subset_iff_eq_interval {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M)
    (hdim2 : Module.finrank F (Submodule.span F (projDualSet M)) = 2) :
    IsLine (interval k (⨅ y ∈ projDualSet M, codeHyperplane M y) U.submodule) ∧
      ∀ L : Set (Grassmannian F k (Fin n → F)),
        (IsLine L ∧ projTopSet F n k U.submodule ⊆ L) ↔
          L = interval k (⨅ y ∈ projDualSet M, codeHyperplane M y) U.submodule := by
  have hYne := projDualSet_nonempty_of_finrank_span_ne_zero (M := M) (by omega)
  have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
  have hI_le : (⨅ y ∈ projDualSet M, codeHyperplane M y) ≤ U.submodule :=
    biInf_codeHyperplane_le hM hYne
  have hI_dim : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k - 1 := by
    rw [hdim2] at hsum; omega
  have hL₀ : IsLine (interval k (⨅ y ∈ projDualSet M, codeHyperplane M y) U.submodule) :=
    isLine_interval hI_le (by omega) U.finrank_submodule
  have hsub₀ :
      projTopSet F n k U.submodule ⊆
        interval k (⨅ y ∈ projDualSet M, codeHyperplane M y) U.submodule :=
    (projTopSet_subset_interval_iff hU hM).mpr ⟨le_rfl, fun K hK ↦ (mem_projTopSet_iff.mp hK).1⟩
  refine ⟨hL₀, fun L ↦ ⟨?_, fun hL ↦ hL ▸ ⟨hL₀, hsub₀⟩⟩⟩
  rintro ⟨hL, hsub⟩
  obtain ⟨S, U', _, _, hSdim, hU'dim, rfl⟩ := isLine_iff.mp hL
  obtain ⟨K₁, K₂, hne12, hK₁, hK₂⟩ :=
    (two_le_finrank_span_projDualSet_iff hU hM).mp (by omega)
  have h1 := inf_eq_and_sup_eq_of_mem_interval_of_ne hSdim hU'dim (hsub hK₁) (hsub hK₂) hne12
  have h2 := inf_eq_and_sup_eq_of_mem_interval_of_ne
    (by omega : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) + 1 = k)
    U.finrank_submodule (hsub₀ hK₁) (hsub₀ hK₂) hne12
  rw [← h1.1, ← h1.2, h2.1, h2.2]

/-- For $1 < k < n - 1$ and a $(k + 1)$-dimensional projective code $U \in \Pi(n, k + 1)$ with
generator matrix $M$, there exists a unique Grassmann line containing $\langle U]_k^\Pi$ if and
only if $\dim_F \langle Y \rangle = 2$. -/
theorem existsUnique_isLine_projTopSet_subset_iff {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M) :
    (∃! L : Set (Grassmannian F k (Fin n → F)), IsLine L ∧ projTopSet F n k U.submodule ⊆ L) ↔
      Module.finrank F (Submodule.span F (projDualSet M)) = 2 := by
  constructor
  · rintro ⟨L₀, ⟨hL₀, hsub₀⟩, huniq⟩
    have hle2 : Module.finrank F (Submodule.span F (projDualSet M)) ≤ 2 :=
      (exists_isLine_projTopSet_subset_iff hk hU hM).mp ⟨L₀, hL₀, hsub₀⟩
    rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
    · exfalso
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hemp := (projTopSet_eq_empty_iff_finrank_span_eq_zero hU hM).mpr h0
        obtain ⟨S, hSU⟩ := exists_finrank_eq_of_le_submodule (A := U.submodule) (r := k - 1)
          (by rw [U.finrank_submodule]; omega)
        obtain ⟨K₀, _, _, hK₀, _⟩ := exists_ne_mem_of_isLine
          (isLine_interval hSU (by rw [S.finrank_submodule]; omega) U.finrank_submodule)
        obtain ⟨L₁, L₂, hL₁, hL₂, hK₀L₁, hK₀_not_L₂⟩ := exists_two_disjoint_lines_of_mem hk hkn K₀
        have heq₁ : L₁ = L₀ := huniq L₁ ⟨hL₁, by rw [hemp]; exact Set.empty_subset _⟩
        have heq₂ : L₂ = L₀ := huniq L₂ ⟨hL₂, by rw [hemp]; exact Set.empty_subset _⟩
        exact hK₀_not_L₂ (heq₂.trans heq₁.symm ▸ hK₀L₁)
      · obtain ⟨K₀, hK₀, huniqK⟩ := (finrank_span_projDualSet_eq_one_iff hU hM).mp h1
        obtain ⟨L₁, L₂, hL₁, hL₂, hK₀L₁, hK₀L₂, hne⟩ :=
          exists_two_lines_containing_singleton hk hkn K₀ (mem_projTopSet_iff.mp hK₀).1
        have hsub₁ : projTopSet F n k U.submodule ⊆ L₁ := fun K hK ↦
          (huniqK K hK).symm ▸ hK₀L₁
        have hsub₂ : projTopSet F n k U.submodule ⊆ L₂ := fun K hK ↦
          (huniqK K hK).symm ▸ hK₀L₂
        exact hne ((huniq L₁ ⟨hL₁, hsub₁⟩).trans (huniq L₂ ⟨hL₂, hsub₂⟩).symm)
    · exact h2
  · intro hdim2
    obtain ⟨_, hchar⟩ := isLine_and_projTopSet_subset_iff_eq_interval hk hU hM hdim2
    exact ⟨_, (hchar _).mpr rfl, fun L hL ↦ (hchar L).mp hL⟩

/-- Over a finite field $F$, for $1 < k < n - 1$ and $U \in \Pi(n, k + 1)$ with generator matrix
$M$, the number of Grassmann lines of $\mathrm{Gr}_F(k, F^n)$ containing $\langle U]_k^\Pi$ equals
$1$ if and only if $\dim_F \langle Y \rangle = 2$. -/
theorem natCard_isLine_projTopSet_subset_eq_one_iff {F : Type*} [Field F] [Finite F]
    {n k : ℕ} (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M) :
    Nat.card {L : Set (Grassmannian F k (Fin n → F)) //
        IsLine L ∧ projTopSet F n k U.submodule ⊆ L} = 1 ↔
      Module.finrank F (Submodule.span F (projDualSet M)) = 2 := by
  have : Finite (Grassmannian F k (Fin n → F)) := finite_grassmannian_of_finite
  rw [← existsUnique_isLine_projTopSet_subset_iff hk hkn hU hM, Nat.card_eq_one_iff_exists]
  refine ⟨fun ⟨L₀, huniq⟩ ↦ ⟨L₀.1, L₀.2, fun L hL ↦ congr_arg Subtype.val (huniq ⟨L, hL⟩)⟩,
    fun ⟨L₀, _, huniq⟩ ↦ ⟨⟨L₀, ‹_›⟩, fun ⟨L, hL⟩ ↦ Subtype.ext (huniq L hL)⟩⟩

end LineContainment

end Papers.arxiv_2509_17958
